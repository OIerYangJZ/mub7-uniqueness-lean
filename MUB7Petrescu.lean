import MUB7UnitLift

/-!
# §2 of the main proof: pairs of bases with a non-unit cross-ratio are of Petrescu type

Let `r` be a primitive cube root of unity, `M = [[-1, r, 1], [r, -r, r²], [1, r², -r²]]`,
`h = (r, r², 1)`, `E = [[1, -1], [-1, 1]]`, `N = [[r², r], [r, r²]]`, and use the blocks
`G = {0,1,2}`, `A = {3,4}`, `D = {5,6}`:
`H_r(u) = [[M, h 1ᵀ, J], [1 hᵀ, uE, N], [J, N, u⁻¹E]]`.
(`MUB7PetrescuHad` checks that `H_r(u) H_r(u)* = 7I` when `r` is a primitive cube root of unity
and `|u| = 1`.)

**Theorem P** (the final output of §2): if a dephased Hadamard matrix has a non-unit entry, then
`H = Δ₁ Π₁ H_r(u) Π₂ Δ₂` with `Δ` unimodular diagonal matrices, `Π` permutation matrices,
`|u| = 1` and `v(u) > 0`.

Ingredients (see `notes/valuation-classes.md`, `notes/three-classes-graph.md`,
`notes/three-classes-rigidity.md` §§3–4, `notes/three-classes-petrescu.md` §§1–2,
`notes/three-classes-boundary.md`, `notes/three-classes-lift.md` §§2–4, and, for four or more
classes, `notes/valuation-table-classification.md`):
* (A1) the valuation table is either additive or, after permutation, of the form
  `α_i + β_j + c σ_ij` (`c > 0`, blocks 3+2+2);
* (A2) the off-diagonal blocks of the leading coefficients have rank one, and the `G×G` block is
  invertible for `H` or for `(H⁻)ᵀ`;
* (A3) the normal form of the leading coefficients (the Petrescu parameter line);
* (A4)–(A6) the boundary equation `u² = 0`, an explicit tangent vector, and the local ideal
  `(Y₁,…,Y₃₄,s²)`, which yield the exact equality.
-/

open Matrix

namespace MUB7

/-- The Petrescu matrix `H_r(u)`. -/
noncomputable def petrescuMat (r u : ℂ) : Matrix (ZMod 7) (ZMod 7) ℂ :=
  (!![-1, r, 1, r, r, 1, 1;
      r, -r, r ^ 2, r ^ 2, r ^ 2, 1, 1;
      1, r ^ 2, -r ^ 2, 1, 1, 1, 1;
      r, r ^ 2, 1, u, -u, r ^ 2, r;
      r, r ^ 2, 1, -u, u, r, r ^ 2;
      1, 1, 1, r ^ 2, r, u⁻¹, -u⁻¹;
      1, 1, 1, r, r ^ 2, -u⁻¹, u⁻¹] : Matrix (Fin 7) (Fin 7) ℂ)

/-- The block pattern `σ`: 1 on `A × A`, -1 on `D × D`, and 0 elsewhere. -/
def petrescuPattern (i j : ZMod 7) : ℝ :=
  if (i = 3 ∨ i = 4) ∧ (j = 3 ∨ j = 4) then 1
  else if (i = 5 ∨ i = 6) ∧ (j = 5 ∨ j = 6) then -1 else 0

section ValuationClasses

open Finset

variable {H : Matrix (ZMod 7) (ZMod 7) ℂ}

/-- The first column is already dephased, so constancy of the valuation differences is exactly
equality of the valuation rows. -/
private noncomputable def wt (H : Matrix (ZMod 7) (ZMod 7) ℂ) (i j : ZMod 7) : ℝ :=
  val (ι (H i j))

private noncomputable def layer (H : Matrix (ZMod 7) (ZMod 7) ℂ) (a : ZMod 7) :
    Finset (ZMod 7) := by
  classical
  exact univ.filter fun i => wt H i = wt H a

private lemma mem_layer (a i : ZMod 7) : i ∈ layer H a ↔ wt H i = wt H a := by
  classical
  simp [layer]

private lemma wt_zero (h : CHad H) (a : ZMod 7) : wt H a 0 = 0 := by
  rw [wt, h.col0, map_one, val_one]

private lemma phase_ne (h : CHad H) (i j : ZMod 7) : ι (H i j) ≠ 0 :=
  map_ne_zero_iff ι ι.injective |>.mpr (norm_ne_zero_iff.mp (by rw [h.norm_one]; exact one_ne_zero))

private lemma layer_proper (h : CHad H) (hP : ∃ i j, ‖ι (H i j)‖ ≠ 1) (a : ZMod 7) :
    ∃ b, b ∉ layer H a := by
  obtain ⟨i, j, hij⟩ := hP
  by_contra! hall
  apply hij
  apply (val_eq_zero_iff (phase_ne h i j)).mp
  change wt H i j = 0
  rw [(mem_layer a i).mp (hall i), ← (mem_layer a 0).mp (hall 0)]
  simp [wt, h.row0, val_one]

private lemma col_sum7 (h : CHad H) {j k : ZMod 7} (hne : j ≠ k) :
    ∑ i, ι (H i j) / ι (H i k) = 0 := by
  simpa only [map_sum, map_div₀, ite_eq_right hne, map_zero] using congrArg ι (h.col_orth j k)

/-- Normalize the potentials by row a. The outer rows need not be units, so red is applied only
on the designated extremal layer. -/
private noncomputable def ratio7 (H : Matrix (ZMod 7) (ZMod 7) ℂ) (a i j : ZMod 7) :=
  ι (H i j) / ι (H a j)

private lemma ratio_ne (h : CHad H) (a i j : ZMod 7) : ratio7 H a i j ≠ 0 :=
  div_ne_zero (phase_ne h _ _) (phase_ne h _ _)

private lemma ratio_val (h : CHad H) (a i j : ZMod 7) :
    val (ratio7 H a i j) = wt H i j - wt H a j :=
  val_div (phase_ne h _ _) (phase_ne h _ _)

private lemma ratio_unit (h : CHad H) {a i : ZMod 7} (hi : i ∈ layer H a) (j : ZMod 7) :
    ‖ratio7 H a i j‖ = 1 := by
  rw [← val_eq_zero_iff (ratio_ne h _ _ _), ratio_val h, (mem_layer a i).mp hi, sub_self]

private lemma col_scaled_sum (h : CHad H) (a : ZMod 7) {j k : ZMod 7} (hne : j ≠ k) :
    ∑ i, ratio7 H a i j / ratio7 H a i k = 0 := by
  have eid (i) : ratio7 H a i j / ratio7 H a i k =
      ι (H i j) / ι (H i k) * (ι (H a k) / ι (H a j)) := by
    simp only [ratio7, div_eq_mul_inv, _root_.mul_inv_rev, inv_inv]
    ring
  simp_rw [eid]
  rw [← sum_mul, col_sum7 h hne, zero_mul]

/-- A sum with a unique strictly minimal term cannot vanish. Dividing first makes that term 1. -/
private lemma min_repeats (f : ZMod 7 → ℂ_[7]) (hf : ∀ i, f i ≠ 0)
    (hs : ∑ i, f i = 0) (a : ZMod 7) : ∃ b, b ≠ a ∧ val (f b) ≤ val (f a) := by
  by_contra! hu
  have he (b) (hba : b ≠ a) : ‖f b / f a‖ < 1 := by
    rw [← val_pos_iff (div_ne_zero (hf b) (hf a)), val_div (hf b) (hf a)]
    exact sub_pos.mpr (hu b hba)
  have hn (b) : ‖f b / f a‖ ≤ 1 := by
    by_cases hba : b = a
    · subst b
      simp [hf]
    exact (he _ hba).le
  have hr := red_sum univ (fun i => f i / f a) (fun i _ => hn i)
  rw [← sum_div, hs, zero_div, red_zero, sum_eq_single a, div_self (hf a), red_one] at hr
  · exact zero_ne_one hr
  · intro b _ hba
    exact (red_eq_zero_iff (hn b)).mpr (he b hba)
  · simp

private lemma wt_extreme (h : CHad H) (a i j k : ZMod 7) :
    ∃ b, b ≠ i ∧ (wt H i j - wt H a j) - (wt H i k - wt H a k) ≤
      (wt H b j - wt H a j) - (wt H b k - wt H a k) := by
  by_cases he : k = j
  · obtain ⟨b, hb⟩ := exists_ne i
    exact ⟨b, hb, by simp [he]⟩
  obtain ⟨b, hb, hle⟩ := min_repeats (fun b => ratio7 H a b k / ratio7 H a b j)
    (fun b => div_ne_zero (ratio_ne h _ _ _) (ratio_ne h _ _ _)) (col_scaled_sum h a he) i
  rw [val_div (ratio_ne h _ _ _) (ratio_ne h _ _ _),
    val_div (ratio_ne h _ _ _) (ratio_ne h _ _ _)] at hle
  simp only [ratio_val h] at hle
  exact ⟨b, hb, by linarith⟩

private noncomputable def classGram (H : Matrix (ZMod 7) (ZMod 7) ℂ) (a : ZMod 7) :
    Matrix (ZMod 7) (ZMod 7) k7 :=
  Matrix.of fun j k => ∑ i ∈ layer H a, red (ratio7 H a i j) / red (ratio7 H a i k)

private lemma classGram_diag (h : CHad H) (a j : ZMod 7) :
    classGram H a j j = ((layer H a).card : k7) := by
  simp only [classGram, of_apply]
  rw [sum_congr rfl (g := fun _ => (1 : k7)) (fun i hi =>
    div_self (red_ne_zero_of_norm_eq_one (ratio_unit h hi _)))]
  simp

private lemma classGram_sq (h : CHad H) (a : ZMod 7) :
    classGram H a * classGram H a = 0 := by
  let X : Matrix (ZMod 7) (↥(layer H a)) k7 :=
    Matrix.of fun j i => red (ratio7 H a i j)
  let Y : Matrix (↥(layer H a)) (ZMod 7) k7 :=
    Matrix.of fun i j => (red (ratio7 H a i j))⁻¹
  have hxy : classGram H a = X * Y := by
    ext j k
    simp only [classGram, Matrix.mul_apply, X, Y, of_apply, div_eq_mul_inv]
    exact sum_subtype (layer H a) (p := fun i => i ∈ layer H a) (fun _ => Iff.rfl) _
  have hyx : Y * X = 0 := by
    ext i b
    let f (j) := (ratio7 H a i j)⁻¹ * ratio7 H a b j
    have hn (j) : ‖f j‖ ≤ 1 := by
      simp [f, norm_mul, norm_inv, ratio_unit h i.property, ratio_unit h b.property]
    have he : ∑ j, f j = ι (∑ j, H b j / H i j) := by
      rw [map_sum]
      refine sum_congr rfl (fun j _ => ?_)
      dsimp [f, ratio7]
      rw [map_div₀]
      field_simp [phase_ne h]
    rw [Matrix.mul_apply, Matrix.zero_apply]
    calc
      _ = ∑ j, red (f j) := by
        refine sum_congr rfl (fun j _ => ?_)
        have hi := ratio_unit h i.property j
        have hb := ratio_unit h b.property j
        rw [show f j = _ from rfl, red_mul (by rw [norm_inv, hi, inv_one]) hb.le, red_inv hi]
        rfl
      _ = red (∑ j, f j) := (red_sum _ f (fun j _ => hn j)).symm
      _ = 0 := by
        rw [he, h.row_orth]
        split <;> simp [red_seven, red_zero, ι_seven]
  rw [hxy, Matrix.mul_assoc, ← Matrix.mul_assoc Y, hyx, Matrix.zero_mul, Matrix.mul_zero]

private lemma classGram_vanish (h : CHad H) {a j k : ZMod 7} (hne : j ≠ k)
    (hgt : ∀ i ∉ layer H a, wt H i k - wt H a k < wt H i j - wt H a j) :
    classGram H a j k = 0 := by
  let f (i) := ratio7 H a i j / ratio7 H a i k
  have hlt (i) (hi : i ∉ layer H a) : ‖f i‖ < 1 := by
    dsimp only [f]
    rw [← val_pos_iff (div_ne_zero (ratio_ne h _ _ _) (ratio_ne h _ _ _)),
      val_div (ratio_ne h _ _ _) (ratio_ne h _ _ _), ratio_val h, ratio_val h]
    exact sub_pos.mpr (hgt i hi)
  have hn (i) : ‖f i‖ ≤ 1 := by
    by_cases hi : i ∈ layer H a
    · simp [f, norm_div, ratio_unit h hi]
    exact (hlt i hi).le
  calc
    classGram H a j k = ∑ i ∈ layer H a, red (f i) := by
      simp only [classGram, of_apply]
      refine sum_congr rfl (fun i hi => ?_)
      have hj := ratio_unit h hi j
      have hk := ratio_unit h hi k
      simp only [f, div_eq_mul_inv, red_mul hj.le (show ‖(ratio7 H a i k)⁻¹‖ ≤ 1 by
        rw [norm_inv, hk, inv_one]), red_inv hk]
    _ = ∑ i, red (f i) := sum_subset (subset_univ _)
      (fun i _ hi => (red_eq_zero_iff (hn i)).mpr (hlt i hi))
    _ = red (∑ i, f i) := (red_sum _ f (fun i _ => hn i)).symm
    _ = 0 := by rw [show ∑ i, f i = 0 from col_scaled_sum h a hne, red_zero]

private lemma card_unit7 {s : Finset (ZMod 7)} (hs : s.Nonempty) {k : ZMod 7} (hk : k ∉ s) :
    (s.card : k7) ≠ 0 := by
  have h := card_lt_univ_of_notMem hk
  rw [ZMod.card] at h
  exact fun he => (not_le.mpr h) (Nat.le_of_dvd (card_pos.mpr hs)
    ((CharP.cast_eq_zero_iff k7 7 _).mp he))

/-- Cut formulation of strong connectivity. If there is no edge from s to its complement, the
compression to s still squares to zero, while its trace is the product of two integers strictly
between 0 and 7. -/
private lemma class_cut (h : CHad H) (hP : ∃ i j, ‖ι (H i j)‖ ≠ 1)
    (a : ZMod 7) (s : Finset (ZMod 7)) (hs : s.Nonempty) {k : ZMod 7} (hk : k ∉ s) :
    ∃ j ∈ s, ∃ l ∉ s, ∃ b ∉ layer H a, wt H b j - wt H a j ≤ wt H b l - wt H a l := by
  by_contra! hn
  let R := classGram H a
  let M : Matrix ↥s ↥s k7 := R.submatrix Subtype.val Subtype.val
  have hnil : IsNilpotent M := by
    refine ⟨2, ?_⟩
    rw [sq]
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    calc
      _ = ∑ l ∈ s, R i l * R l j :=
        (sum_subtype s (p := fun l => l ∈ s) (fun _ => Iff.rfl) (fun l => R i l * R l j)).symm
      _ = ∑ l, R i l * R l j := by
        apply sum_subset (subset_univ _)
        intro l _ hl
        have hil : (i : ZMod 7) ≠ l := ne_of_mem_of_not_mem i.property hl
        rw [show R i l = 0 from classGram_vanish h hil (hn _ i.property _ hl), zero_mul]
      _ = 0 := by rw [← Matrix.mul_apply, show R * R = 0 from classGram_sq h a, Matrix.zero_apply]
  have htr : M.trace = 0 := (Matrix.isNilpotent_trace_of_isNilpotent hnil).eq_zero
  have hd (i : ↥s) : M i i = ((layer H a).card : k7) := classGram_diag h _ _
  obtain ⟨b, hb⟩ := layer_proper h hP a
  have hnz := mul_ne_zero (card_unit7 hs hk)
    (card_unit7 (show (layer H a).Nonempty from ⟨a, (mem_layer _ _).mpr rfl⟩) hb)
  apply hnz
  simpa [Matrix.trace, Matrix.diag_apply, hd, nsmul_eq_mul] using htr

/-- A cut for a designated outer row b yields a pair of columns along which b strictly increases
while the other outer row does not increase. -/
private lemma class_step (h : CHad H) (hP : ∃ i j, ‖ι (H i j)‖ ≠ 1)
    {a b : ZMod 7} (hb : b ∉ layer H a) :
    ∃ j k c, c ∉ layer H a ∧ wt H b k - wt H a k < wt H b j - wt H a j ∧
      wt H c j - wt H a j ≤ wt H c k - wt H a k := by
  let x (i) := wt H b i - wt H a i
  obtain ⟨k, -, hk⟩ := exists_min_image univ x univ_nonempty
  have hne : (univ.filter fun i => x k < x i).Nonempty := by
    by_contra hn
    have he (i) : x i = x k := le_antisymm (not_lt.mp fun hi =>
      hn ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩) (hk i (mem_univ i))
    apply hb
    rw [mem_layer]
    ext i
    have hi := (he i).trans (he 0).symm
    simp only [x, wt_zero h, sub_self, sub_eq_zero] at hi
    exact hi
  obtain ⟨j, hj, l, hl, c, hc, hc'⟩ := class_cut h hP a _ hne
    (k := k) (by simp)
  have hkl : x l ≤ x k := le_of_not_gt fun he => hl (mem_filter.mpr ⟨mem_univ _, he⟩)
  exact ⟨j, l, c, hc, hkl.trans_lt (mem_filter.mp hj).2, hc'⟩

/-- For the increments of the three outer coordinates, neither the positive maximum nor the
negative minimum may be attained by a single term. -/
private def tied (x y z : ℝ) : Prop :=
  (0 < x → x ≤ y ∨ x ≤ z) ∧ (0 < y → y ≤ x ∨ y ≤ z) ∧ (0 < z → z ≤ x ∨ z ≤ y) ∧
  (x < 0 → y ≤ x ∨ z ≤ x) ∧ (y < 0 → x ≤ y ∨ z ≤ y) ∧ (z < 0 → x ≤ z ∨ y ≤ z)

private lemma tied_move {x y z : ℝ} (h : tied x y z) (hx : 0 < x) (hz : z ≤ 0) :
    y = x ∧ z = 0 := by
  unfold tied at h
  grind

private lemma tied_distinct {x y z : ℝ} (h : tied x y z) (hne : x < y) :
    (z < 0 ∧ x = z) ∨ (0 < z ∧ y = z) := by
  obtain ⟨_, h2, h3, h4, _, h6⟩ := h
  by_cases hy : 0 < y
  · have hyz := (h2 hy).resolve_left hne.not_ge
    exact Or.inr ⟨hy.trans_le hyz, le_antisymm hyz
      ((h3 (hy.trans_le hyz)).elim (fun h' => h'.trans hne.le) id)⟩
  have hx : x < 0 := hne.trans_le (not_lt.mp hy)
  have hzx := (h4 hx).resolve_left hne.not_ge
  exact Or.inl ⟨hzx.trans_lt hx, le_antisymm
    ((h6 (hzx.trans_lt hx)).elim id (fun h' => hne.le.trans h')) hzx⟩

private lemma tied_swap {x y z : ℝ} (h : tied x y z) : tied y x z :=
  ⟨h.2.1, h.1, fun hz => (h.2.2.1 hz).symm, h.2.2.2.2.1, h.2.2.2.1,
    fun hz => (h.2.2.2.2.2 hz).symm⟩

/-- If two columns differ by (d,d,0), comparing a third column with each of them shows that the
increments of the first two coordinates coincide. -/
private lemma tied_translate {x y z d : ℝ} (hd : 0 < d)
    (h : tied x y z) (h' : tied (x-d) (y-d) z) : x = y := by
  have aux {u v : ℝ} (h₁ : tied u v z) (h₂ : tied (u-d) (v-d) z) : ¬ u < v := by
    intro he
    rcases tied_distinct h₁ he with ha | ha <;>
      rcases tied_distinct h₂ (sub_lt_sub_right he d) with hb | hb <;> linarith
  exact le_antisymm (not_lt.mp (aux (tied_swap h) (tied_swap h'))) (not_lt.mp (aux h h'))

private lemma layer_card_le (h : CHad H) (hP : ∃ i j, ‖ι (H i j)‖ ≠ 1)
    (a : ZMod 7) : (layer H a).card ≤ 3 := by
  classical
  by_contra! hc
  let D (b j : ZMod 7) := wt H b j - wt H a j
  have hzero (b) (hb : b ∈ layer H a) (j) : D b j = 0 := by
    simp [D, (mem_layer a b).mp hb]
  obtain ⟨b, hb⟩ := layer_proper h hP a
  obtain ⟨j, k, c, hc', hb', hcle⟩ := class_step h hP hb
  change D b k < D b j at hb'
  change D c j ≤ D c k at hcle
  obtain ⟨e, heb, he⟩ := wt_extreme h a b j k
  change D b j - D b k ≤ D e j - D e k at he
  have he' : e ∉ layer H a := by
    intro hm
    rw [hzero e hm, hzero e hm] at he
    linarith
  have hbc : b ≠ c := by rintro rfl; linarith
  have hec : e ≠ c := by rintro rfl; linarith
  have ht : ({b, e, c} : Finset (ZMod 7)) = (layer H a)ᶜ := by
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff, hb, he', hc']
    · rw [card_compl, ZMod.card, card_eq_three.mpr ⟨b, e, c, heb.symm, hbc, hec, rfl⟩]
      omega
  have cover (i) (hi : i ∉ layer H a) : i = b ∨ i = e ∨ i = c := by
    have hi' := mem_compl.mpr hi
    rwa [← ht, mem_insert, mem_insert, mem_singleton] at hi'
  have pos (i l m : ZMod 7) (hi : 0 < D i l - D i m) :
      ∃ u, u ≠ i ∧ (u = b ∨ u = e ∨ u = c) ∧ D i l - D i m ≤ D u l - D u m := by
    obtain ⟨u, hne, hle⟩ := wt_extreme h a i l m
    change D i l - D i m ≤ D u l - D u m at hle
    refine ⟨u, hne, cover _ ?_, hle⟩
    intro hu
    rw [hzero _ hu, hzero _ hu] at hle
    linarith
  have Ht (l m : ZMod 7) : tied (D b l - D b m) (D e l - D e m) (D c l - D c m) := by
    unfold tied
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hp
      obtain ⟨u, hu, hdis, hle⟩ := pos b l m hp
      grind
    · intro hp
      obtain ⟨u, hu, hdis, hle⟩ := pos e l m hp
      grind
    · intro hp
      obtain ⟨u, hu, hdis, hle⟩ := pos c l m hp
      grind
    · intro hp
      obtain ⟨u, hu, hdis, hle⟩ := pos b m l (by linarith)
      grind
    · intro hp
      obtain ⟨u, hu, hdis, hle⟩ := pos e m l (by linarith)
      grind
    · intro hp
      obtain ⟨u, hu, hdis, hle⟩ := pos c m l (by linarith)
      grind
  obtain ⟨heq, hc0⟩ := tied_move (Ht j k) (sub_pos.mpr hb') (sub_nonpos.mpr hcle)
  have agree (l) : D b l - D b k = D e l - D e k := by
    refine tied_translate (sub_pos.mpr hb') (Ht l k) ?_
    rw [sub_sub_sub_cancel_right, ← heq, sub_sub_sub_cancel_right]
    simpa only [sub_eq_zero.mp hc0] using Ht l j
  obtain ⟨l, m, i, hi, hcl, hil⟩ := class_step h hP hc'
  change D c m < D c l at hcl
  change D i l ≤ D i m at hil
  have hmax := (Ht l m).2.2.1 (sub_pos.mpr hcl)
  rcases cover _ hi with rfl | rfl | rfl <;> rcases hmax with hmax | hmax <;>
    linarith [agree l, agree m]

private lemma layer_count_ge (h : CHad H) (hP : ∃ i j, ‖ι (H i j)‖ ≠ 1) :
    3 ≤ (univ.image (wt H)).card := by
  classical
  have hc := card_le_mul_card_image (f := wt H) univ 3 (by
    intro r hr
    obtain ⟨a, _, rfl⟩ := mem_image.mp hr
    exact layer_card_le h hP a)
  rw [card_univ, ZMod.card] at hc
  omega

/-- With exactly three classes, take any class a and another class b. The cut for b yields a pair
of columns on which a alone occupies the highest layer, so a is not a singleton class. -/
private lemma not_singleton_of_three (h : CHad H) (hP : ∃ i j, ‖ι (H i j)‖ ≠ 1)
    {a b c : ZMod 7} (hab : wt H a ≠ wt H b)
    (cover : ∀ i, wt H i = wt H a ∨ wt H i = wt H b ∨ wt H i = wt H c) :
    2 ≤ (layer H a).card := by
  obtain ⟨j, k, u, hu, ha, hle⟩ := class_step h hP (mt (mem_layer b a).mp hab)
  have huc : wt H u = wt H c := by
    rcases cover u with h' | h' | h'
    · rw [h'] at hle
      linarith
    · exact (hu ((mem_layer _ _).mpr h')).elim
    exact h'
  rw [huc] at hle
  obtain ⟨e, he, he'⟩ := wt_extreme h b a j k
  have heq : wt H e = wt H a := by
    rcases cover e with h' | h' | h'
    · exact h'
    · rw [h'] at he'
      linarith
    · rw [h'] at he'
      linarith
  exact one_lt_card.mpr ⟨e, (mem_layer _ _).mpr heq, a, (mem_layer _ _).mpr rfl, he⟩

private lemma ne_two_k7 : (2 : k7) ≠ 0 := by
  simpa only [Nat.cast_ofNat] using
    (mt (CharP.cast_eq_zero_iff k7 7 2).mp (by decide : ¬ 7 ∣ 2))

private lemma ne_three_k7 : (3 : k7) ≠ 0 := by
  simpa only [Nat.cast_ofNat] using
    (mt (CharP.cast_eq_zero_iff k7 7 3).mp (by decide : ¬ 7 ∣ 3))

private lemma three_distinct_squares {x y z : k7} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (h : x + y + z = 0) (h' : x⁻¹ + y⁻¹ + z⁻¹ = 0) : x^2 ≠ y^2 := by
  intro e
  field_simp at h'
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ e with rfl | e
  · apply mul_ne_zero ne_three_k7 (pow_ne_zero 2 hx)
    linear_combination 2*x*h - h'
  · apply hz
    linear_combination h - e

/-- For any seven nonzero residues whose sum and sum of inverses both vanish, some value has no
negative among them. If every value were paired with its negative, two pairs could be removed;
the three remaining terms have pairwise distinct squares, but their negatives could only come from
the two removed pairs. -/
private lemma isolated_value (u : ZMod 7 → k7) (hu : ∀ j, u j ≠ 0)
    (hs : ∑ i, u i = 0) (hi : ∑ i, (u i)⁻¹ = 0) : ∃ j, ∀ k, u j ≠ -u k := by
  classical
  by_contra! h
  have ne {i j} (he : u i = -u j) : i ≠ j := by
    rintro rfl
    apply mul_ne_zero ne_two_k7 (hu i)
    linear_combination he
  obtain ⟨b, hb⟩ := h 0
  have hb0 := ne hb
  obtain ⟨c, hc⟩ : ∃ c, (u c)^2 ≠ (u 0)^2 := by
    by_contra! hall
    let s := univ.filter fun i => u i = u 0
    have h1 : 0 ∈ s := by simp [s]
    have h2 : b ∉ s := by
      intro he
      rw [(mem_filter.mp he).2] at hb
      exact ne hb rfl
    have hh (i) (hi : i ∈ sᶜ) : u i = -u 0 :=
      (eq_or_eq_neg_of_sq_eq_sq _ _ (hall i)).resolve_left
        fun he => (mem_compl.mp hi) (mem_filter.mpr ⟨mem_univ i, he⟩)
    have ht := (sum_add_sum_compl s u).trans hs
    rw [sum_eq_card_nsmul (fun i hi => (mem_filter.mp hi).2), sum_eq_card_nsmul hh,
      nsmul_eq_mul, nsmul_eq_mul] at ht
    have hcard : (s.card : k7) + (sᶜ.card : k7) = 0 := by
      rw [← Nat.cast_add, card_add_card_compl, ZMod.card]
      exact CharP.cast_eq_zero k7 7
    apply mul_ne_zero (mul_ne_zero ne_two_k7 (card_unit7 ⟨0, h1⟩ h2)) (hu 0)
    linear_combination ht + u 0 * hcard
  obtain ⟨d, hd⟩ := h c
  have hcd := ne hd
  have hb' : (u b)^2 = (u 0)^2 := by rw [hb, neg_sq]
  have hd' : (u d)^2 = (u c)^2 := by rw [hd, neg_sq]
  have hac : (0 : ZMod 7) ≠ c := by rintro rfl; exact hc rfl
  have had : (0 : ZMod 7) ≠ d := by rintro rfl; exact hc hd'.symm
  have hbc : b ≠ c := by rintro rfl; exact hc hb'
  have hbd : b ≠ d := by rintro rfl; exact hc (hd'.symm.trans hb')
  let A : Finset (ZMod 7) := {0, b, c, d}
  have hA : Aᶜ.card = 3 := by
    rw [card_compl, ZMod.card, show A.card = 4 by simp [A, hb0, hac, had, hbc, hbd, hcd]]
  have sumA (v : ZMod 7 → k7) (hv : ∑ j, v j = 0)
      (h₁ : v 0 = -v b) (h₂ : v c = -v d) : ∑ j ∈ Aᶜ, v j = 0 := by
    have h' := (sum_compl_add_sum A v).trans hv
    have hzero : ∑ j ∈ A, v j = 0 := by
      simp only [A, sum_insert (show (0 : ZMod 7) ∉ ({b,c,d} : Finset _) by simp [hb0,hac,had]),
        sum_insert (show b ∉ ({c,d} : Finset _) by simp [hbc,hbd]), sum_pair hcd, h₁, h₂]
      ring
    simpa [hzero] using h'
  have h₁ := sumA u hs hb hd
  have h₂ := sumA (fun i => (u i)⁻¹) hi (by simp [hb]) (by simp [hd])
  obtain ⟨i, j, k, hij, hik, hjk, hrest⟩ := card_eq_three.mp hA
  rw [hrest, sum_insert (by simp [hij, hik]), sum_pair hjk, ← add_assoc] at h₁ h₂
  have hij' := three_distinct_squares (hu i) (hu j) (hu k) h₁ h₂
  have hik' := three_distinct_squares (hu i) (hu k) (hu j)
    (by linear_combination h₁) (by linear_combination h₂)
  have hjk' := three_distinct_squares (hu j) (hu k) (hu i)
    (by linear_combination h₁) (by linear_combination h₂)
  have hh (l) (hl : l ∈ Aᶜ) : (u l)^2 = (u 0)^2 ∨ (u l)^2 = (u c)^2 := by
    obtain ⟨m, hm⟩ := h l
    have hlm := ne hm
    have hsq : (u l)^2 = (u m)^2 := by rw [hm, neg_sq]
    by_cases hma : m ∈ A
    · simp only [A, mem_insert, mem_singleton] at hma
      rcases hma with rfl | rfl | rfl | rfl
      · exact Or.inl hsq
      · exact Or.inl (hsq.trans hb')
      · exact Or.inr hsq
      · exact Or.inr (hsq.trans hd')
    have hm' := mem_compl.mpr hma
    simp only [hrest, mem_insert, mem_singleton] at hl hm'
    grind
  rw [hrest] at hh
  have hi' := hh i (by simp)
  have hj' := hh j (by simp)
  have hk' := hh k (by simp)
  grind

private lemma row_red_sum (h : CHad H) {a b : ZMod 7}
    (hb : b ∈ layer H a) (hne : b ≠ a) : ∑ j, red (ratio7 H a b j) = 0 := by
  rw [← red_sum _ _ (fun i _ => (ratio_unit h hb i).le)]
  have he : ∑ j, ratio7 H a b j = 0 := by
    simpa only [ratio7, map_sum, map_div₀, ite_eq_right hne, map_zero] using
      congrArg ι (h.row_orth b a)
  rw [he, red_zero]

/-- The leading-term ratio of two row classes. If the other two relative coordinates of two
columns both strictly increase, the sum of these two terms must vanish. -/
private lemma double_values (h : CHad H) {a b c : ZMod 7}
    (hA : (layer H a).card = 2)
    (cover : ∀ i, wt H i = wt H a ∨ wt H i = wt H b ∨ wt H i = wt H c) :
    ∃ u : ZMod 7 → k7, ((∑ i, u i) = 0 ∧ ∑ i, (u i)⁻¹ = 0) ∧
      (∀ j, u j ≠ 0) ∧ (∃ p, ∀ j, u p ≠ -u j) ∧
      (∀ j k, classGram H a j k = 1 + u j / u k) ∧
      ∀ j k, wt H b j - wt H a j < wt H b k - wt H a k →
        wt H c j - wt H a j < wt H c k - wt H a k → u j = -u k := by
  obtain ⟨e, he, hea⟩ := exists_mem_ne (show 1 < (layer H a).card by omega) a
  have heq : layer H a = {a,e} := by
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset ((mem_layer _ _).mpr rfl) (singleton_subset_iff.mpr he)
    · rw [hA, card_eq_two.mpr ⟨a, e, hea.symm, rfl⟩]
  let u := fun j => red (ratio7 H a e j)
  have hu (j) : u j ≠ 0 := red_ne_zero_of_norm_eq_one (ratio_unit h he j)
  have hi : ∑ j, (u j)⁻¹ = 0 := by
    have ha : a ∈ layer H e := (mem_layer _ _).mpr ((mem_layer _ _).mp he).symm
    rw [← row_red_sum h ha hea.symm]
    apply sum_congr rfl
    intro j _
    rw [show u j = _ from rfl, ← red_inv (ratio_unit h he j)]
    simp [ratio7]
  have hv (j k) : classGram H a j k = 1 + u j / u k := by
    simp only [classGram, of_apply, heq, sum_pair hea.symm]
    have hra (l) : ratio7 H a a l = 1 := div_self (phase_ne h _ _)
    rw [hra, hra, red_one, div_one]
  refine ⟨u, ⟨row_red_sum h he hea, hi⟩, hu, isolated_value u hu (row_red_sum h he hea) hi, hv, ?_⟩
  intro j k h1 h2
  have hz : classGram H a k j = 0 := by
    apply classGram_vanish h (by rintro rfl; exact lt_irrefl _ h1)
    intro i hia
    rcases cover i with hi | hi | hi
    · exact (hia ((mem_layer _ _).mpr hi)).elim
    · rwa [hi]
    · rwa [hi]
  rw [hv, ← neg_eq_iff_add_eq_zero, eq_div_iff (hu j)] at hz
  linear_combination -hz

private lemma opp_symm {a b : k7} : a = -b ↔ b = -a := by
  constructor <;> intro h <;> rw [h, neg_neg]

/-- Project onto the difference of the two double row classes. A point across layers is adjacent
in at least one of the two graphs, so the two isolated points lie in the same layer, and the
points outside the layer have a common neighbour in both graphs. -/
private lemma two_levels (h : CHad H) {a b c : ZMod 7} (hab : wt H a ≠ wt H b)
    (hA : (layer H a).card = 2) (hB : (layer H b).card = 2)
    (cover : ∀ i, wt H i = wt H a ∨ wt H i = wt H b ∨ wt H i = wt H c) :
    ∃ p r q, wt H b p - wt H a p ≠ wt H b q - wt H a q ∧
      wt H b p - wt H a p = wt H b r - wt H a r ∧
      (∀ j, wt H b j - wt H a j = wt H b p - wt H a p ∨
        wt H b j - wt H a j = wt H b q - wt H a q) ∧
      (∀ j, wt H b p - wt H a p < wt H b j - wt H a j →
        wt H c j - wt H a j ≤ wt H c p - wt H a p ∧
        wt H c r - wt H b r ≤ wt H c j - wt H b j) ∧
      (∀ j, wt H b j - wt H a j < wt H b p - wt H a p →
        wt H c j - wt H b j ≤ wt H c r - wt H b r ∧
        wt H c p - wt H a p ≤ wt H c j - wt H a j) := by
  obtain ⟨u, -, hu, ⟨p, hp⟩, -, eA⟩ := double_values h hA cover
  obtain ⟨v, -, hv, ⟨r, hr⟩, -, eB⟩ := double_values (b := a) (c := c) h hB
    (fun i => by rcases cover i with e | e | e <;> tauto)
  let x j := wt H b j - wt H a j
  have edge (j k) (hx : x j < x k) : u j = -u k ∨ v j = -v k := by
    dsimp only [x] at hx
    by_cases hy : wt H c j - wt H a j < wt H c k - wt H a k
    · exact Or.inl (eA _ _ hx hy)
    exact Or.inr (by rw [opp_symm]; exact eB k j (by linarith) (by linarith))
  have ed (j k) (hx : x j ≠ x k) : u j = -u k ∨ v j = -v k := by
    rcases lt_or_gt_of_ne hx with hx | hx
    · exact edge _ _ hx
    rw [opp_symm, opp_symm (a := v j)]
    exact edge _ _ hx
  have hpr : x p = x r := by
    by_contra hn
    exact hr p (opp_symm.mp ((ed _ _ hn).resolve_left (hp r)))
  obtain ⟨q, hq⟩ : ∃ q, x q ≠ x p := by
    by_contra! hn
    apply hab
    ext j
    have h' := (hn j).trans (hn 0).symm
    simp only [x, wt_zero h, sub_self, sub_eq_zero] at h'
    exact h'.symm
  have out (j) (hj : x j ≠ x p) : u j = -u r ∧ v j = -v p :=
    ⟨(ed _ _ (show x j ≠ x r by rwa [← hpr])).resolve_right
      (fun he => hr j (opp_symm.mp he)),
     (ed j p hj).resolve_left (fun he => hp j (opp_symm.mp he))⟩
  refine ⟨p, r, q, hq.symm, hpr, fun j => or_iff_not_imp_left.mpr fun hj => ?_, ?_, ?_⟩
  case refine_2 =>
    intro j hj
    dsimp only [x] at hpr
    exact ⟨le_of_not_gt (fun hg => hp _ (eA _ _ hj hg)), le_of_not_gt (fun hg =>
      hr _ (opp_symm.mp (eB j r (by linarith) hg)))⟩
  case refine_3 =>
    intro j hj
    dsimp only [x] at hpr
    exact ⟨le_of_not_gt (fun hg => hr _ (eB r j (by linarith) hg)), le_of_not_gt (fun hg =>
      hp _ (opp_symm.mp (eA _ _ hj hg)))⟩
  change x j = x q
  by_contra hn
  rcases ed _ _ hn with he | he
  · apply mul_ne_zero ne_two_k7 (hu j)
    linear_combination he + (out j hj).1 - (out q hq).1
  · apply mul_ne_zero ne_two_k7 (hv j)
    linear_combination he + (out j hj).2 - (out q hq).2

private lemma red_div7 {x y : ℂ_[7]} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    red (x / y) = red x / red y := by
  rw [div_eq_mul_inv, div_eq_mul_inv, red_mul hx.le (by rw [norm_inv, hy, inv_one]), red_inv hy]

private noncomputable def coord (H : Matrix (ZMod 7) (ZMod 7) ℂ) (a b i j : ZMod 7) :=
  ratio7 H a b i / ratio7 H a b j

private lemma coord_unit (h : CHad H) {a b i j : ZMod 7}
    (he : wt H b i - wt H a i = wt H b j - wt H a j) :
    ‖coord H a b i j‖ = 1 := by
  rw [coord, ← val_eq_zero_iff (div_ne_zero (ratio_ne h _ _ _) (ratio_ne h _ _ _)),
    val_div (ratio_ne h _ _ _) (ratio_ne h _ _ _), ratio_val h, ratio_val h, he, sub_self]

private lemma disjoint_layer {a b : ZMod 7} (hab : wt H a ≠ wt H b) :
    Disjoint (layer H a) (layer H b) := by
  exact disjoint_left.mpr fun _ hi hj => hab (((mem_layer _ _).mp hi).symm.trans
    ((mem_layer _ _).mp hj))

/-- Two columns have the same order difference on the first two groups and a higher order
difference on the third group. Only the Gram sums of two classes remain. -/
private lemma two_gram (h : CHad H) {a b c : ZMod 7} (hab : wt H a ≠ wt H b)
    (cover : ∀ i, wt H i = wt H a ∨ wt H i = wt H b ∨ wt H i = wt H c)
    {j k : ZMod 7} (he : wt H b j - wt H a j = wt H b k - wt H a k)
    (hlt : wt H c k - wt H a k < wt H c j - wt H a j) :
    classGram H a j k + classGram H b j k * red (coord H a b j k) = 0 := by
  let A := layer H a
  let B := layer H b
  let f i := ratio7 H a i j / ratio7 H a i k
  have hne : j ≠ k := by rintro rfl; exact lt_irrefl _ hlt
  have heq (i) (hi : i ∈ A ∪ B) : wt H i j - wt H a j = wt H i k - wt H a k := by
    rcases mem_union.mp hi with hi | hi
    · simp [(mem_layer _ _).mp hi]
    rwa [(mem_layer _ _).mp hi]
  have ht (i) (hi : i ∉ A ∪ B) : ‖f i‖ < 1 := by
    have hci : wt H i = wt H c := by
      rcases cover i with h' | h' | h'
      · exact (hi (mem_union_left _ ((mem_layer _ _).mpr h'))).elim
      · exact (hi (mem_union_right _ ((mem_layer _ _).mpr h'))).elim
      exact h'
    dsimp [f]
    rw [← val_pos_iff (div_ne_zero (ratio_ne h _ _ _) (ratio_ne h _ _ _)),
      val_div (ratio_ne h _ _ _) (ratio_ne h _ _ _), ratio_val h, ratio_val h, hci]
    exact sub_pos.mpr hlt
  have hn (i) : ‖f i‖ ≤ 1 := by
    by_cases hi : i ∈ A ∪ B
    · exact (coord_unit h (heq _ hi)).le
    exact (ht _ hi).le
  have h1 : classGram H a j k = ∑ i ∈ A, red (f i) := by
    simp only [classGram, of_apply, A]
    exact sum_congr rfl fun i hi => (red_div7 (ratio_unit h hi j) (ratio_unit h hi k)).symm
  have h2 : classGram H b j k * red (coord H a b j k) = ∑ i ∈ B, red (f i) := by
    simp only [classGram, of_apply, B, sum_mul]
    refine sum_congr rfl fun i hi => ?_
    rw [← red_div7 (ratio_unit h hi j) (ratio_unit h hi k),
      ← red_mul (by rw [norm_div, ratio_unit h hi, ratio_unit h hi, div_one]) (coord_unit h he).le]
    congr 1
    unfold f coord ratio7
    field_simp [phase_ne h]
  rw [h1, h2, ← sum_union (disjoint_layer hab), sum_subset (subset_univ _)
    (fun i _ hi => (red_eq_zero_iff (hn i)).mpr (ht i hi)), ← red_sum _ _ (fun i _ => hn i),
    show ∑ i, f i = 0 from col_scaled_sum h a hne, red_zero]

private lemma no_middle (h : CHad H) {a b c : ZMod 7} (hab : wt H a ≠ wt H b)
    (cover : ∀ i, wt H i = wt H a ∨ wt H i = wt H b ∨ wt H i = wt H c)
    {l m r : ZMod 7}
    (hml : wt H b m - wt H a m = wt H b l - wt H a l)
    (hrm : wt H b r - wt H a r = wt H b m - wt H a m)
    (hl : wt H c l - wt H a l < wt H c m - wt H a m)
    (hr : wt H c m - wt H a m < wt H c r - wt H a r)
    (h1 : classGram H a m l = 2)
    (h2 : classGram H a r m = classGram H a r l)
    (h3 : classGram H b r m = 2)
    (h4 : classGram H b r l = classGram H b m l) : False := by
  have e₁ := two_gram h hab cover hml hl
  have e₂ := two_gram h hab cover hrm hr
  have e₃ := two_gram h hab cover (hrm.trans hml) (hl.trans hr)
  have hn := red_ne_zero_of_norm_eq_one (coord_unit h hrm)
  have hm : red (coord H a b r l) = red (coord H a b r m) * red (coord H a b m l) := by
    rw [← red_mul (coord_unit h hrm).le (coord_unit h hml).le]
    congr 1
    unfold coord
    field_simp [ratio_ne h]
  rw [h1] at e₁
  rw [h2, h3] at e₂
  rw [h4, hm] at e₃
  apply mul_ne_zero (mul_ne_zero ne_two_k7 ne_two_k7) hn
  linear_combination e₂ - e₃ + red (coord H a b r m) * e₁

/-- The strong connectivity constraint of the third class, in the coordinates y and y-x. -/
private def noGap (x y : ZMod 7 → ℝ) : Prop :=
  ∀ s : Finset (ZMod 7), s.Nonempty → ∀ k, k ∉ s →
    ∃ i ∈ s, ∃ j ∉ s, y j ≤ y i ∨ y j - x j ≤ y i - x i

private lemma close_gap {x y : ZMod 7 → ℝ} {d : ℝ} (hd : 0 < d)
    (hx : ∀ i, x i = 0 ∨ x i = d) (hy : ∃ i, x i = d)
    (hgap : noGap x y)
    (hmid : ∀ i l r, x i = 0 → x l = d → x r = d → y l - d < y i → y i < y r → False) :
    ∃ v : ℝ, ∀ i, (x i = 0 ∧ (y i = v - d ∨ y i = v)) ∨ (x i = d ∧ y i = v) := by
  let Y := univ.filter fun i => x i = d
  have hY : Y.Nonempty := by
    obtain ⟨i, hi⟩ := hy
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  obtain ⟨l, hl, hmin⟩ := exists_min_image Y y hY
  obtain ⟨r, hr, hmax⟩ := exists_max_image Y y hY
  have hxl := (mem_filter.mp hl).2
  have hxr := (mem_filter.mp hr).2
  have hlr := hmin r hr
  have low (i) (hi : x i = d) := hmin i (mem_filter.mpr ⟨mem_univ _, hi⟩)
  have high (i) (hi : x i = d) := hmax i (mem_filter.mpr ⟨mem_univ _, hi⟩)
  have hg (i) (hi : x i = 0) : y i ≤ y l - d ∨ y r ≤ y i :=
    or_iff_not_imp_left.mpr fun hn => le_of_not_gt (hmid i l r hi hxl hxr (not_le.mp hn))
  have he : y l = y r := by
    by_contra hne
    have he := hlr.lt_of_ne hne
    let s := univ.filter fun i => y i ≤ y l
    obtain ⟨i, hi, j, hj, hj'⟩ := hgap s ⟨l, by simp [s]⟩ r (by simp [s, he.not_ge])
    have hi' := (mem_filter.mp hi).2
    have hjl : y l < y j := lt_of_not_ge (fun h' => hj (mem_filter.mpr ⟨mem_univ _, h'⟩))
    have hig : y i - x i ≤ y l - d := by
      rcases hx i with hi0 | hid
      · rcases hg i hi0 with h' | h' <;> linarith
      · linarith
    rcases hj' with h' | h'
    · linarith
    rcases hx j with hj0 | hjd <;> linarith
  have ylo (k) : y l - d ≤ y k := by
    by_contra! h
    let s := univ.filter fun i => y i < y l - d
    obtain ⟨i, hi, j, hj, hj'⟩ := hgap s ⟨k, mem_filter.mpr ⟨mem_univ _, h⟩⟩ l
      (by simp [s, show ¬ y l < y l - d by linarith])
    have hil := (mem_filter.mp hi).2
    have hjl : y l - d ≤ y j := le_of_not_gt fun h' => hj (mem_filter.mpr ⟨mem_univ _, h'⟩)
    have hix : 0 ≤ x i := by rcases hx i with h' | h' <;> linarith
    rcases hj' with h' | h'
    · linarith
    rcases hx j with hj0 | hjd
    · linarith
    linarith [low j hjd]
  have yhi (k) : y k ≤ y r := by
    by_contra! h
    let s := univ.filter fun i => y i ≤ y r
    obtain ⟨i, hi, j, hj, hj'⟩ := hgap s ⟨r, by simp [s]⟩ k (by simp [s, h.not_ge])
    have hil := (mem_filter.mp hi).2
    have hjl : y r < y j := lt_of_not_ge fun h' => hj (mem_filter.mpr ⟨mem_univ _, h'⟩)
    have hix : 0 ≤ x i := by rcases hx i with h' | h' <;> linarith
    rcases hx j with hj0 | hjd
    · rcases hj' with h' | h' <;> linarith
    linarith [high j hjd]
  refine ⟨y l, fun i => ?_⟩
  rcases hx i with hi | hi
  · refine Or.inl ⟨hi, ?_⟩
    rcases hg i hi with h' | h'
    · exact Or.inl (le_antisymm h' (ylo i))
    exact Or.inr ((le_antisymm (yhi i) h').trans he.symm)
  · exact Or.inr ⟨hi, le_antisymm ((high i hi).trans he.ge) (low i hi)⟩

private def triad (x y : ZMod 7 → ℝ) (d v : ℝ) : Prop :=
  ∀ i, (x i = 0 ∧ (y i = v - d ∨ y i = v)) ∨ (x i = d ∧ y i = v)

private lemma three_geometry (h : CHad H) (hP : ∃ i j, ‖ι (H i j)‖ ≠ 1)
    {a b c : ZMod 7} (hab : wt H a ≠ wt H b)
    (hA : (layer H a).card = 2) (hB : (layer H b).card = 2)
    (cover : ∀ i, wt H i = wt H a ∨ wt H i = wt H b ∨ wt H i = wt H c)
    (p r q : ZMod 7)
    (hpq : wt H b p - wt H a p < wt H b q - wt H a q)
    (hpr : wt H b p - wt H a p = wt H b r - wt H a r)
    (levels : ∀ i, wt H b i - wt H a i = wt H b p - wt H a p ∨
      wt H b i - wt H a i = wt H b q - wt H a q)
    (bounds : ∀ i, wt H b p - wt H a p < wt H b i - wt H a i →
      wt H c i - wt H a i ≤ wt H c p - wt H a p ∧
      wt H c r - wt H b r ≤ wt H c i - wt H b i) :
    ∃ m d v, 0 < d ∧ triad (fun i => wt H b i - wt H a i - m)
      (fun i => wt H c i - wt H a i) d v := by
  let m := wt H b p - wt H a p
  let d := wt H b q - wt H a q - m
  let x i := wt H b i - wt H a i - m
  let y i := wt H c i - wt H a i
  have hd : 0 < d := sub_pos.mpr hpq
  have hx (i) : x i = 0 ∨ x i = d := by
    rcases levels i with e | e
    · exact Or.inl (sub_eq_zero.mpr e)
    · exact Or.inr (congrArg (· - m) e)
  have gap : noGap x y := by
    intro s hs k hk
    obtain ⟨i, hi, j, hj, u, hu, hle⟩ := class_cut h hP c s hs hk
    refine ⟨i, hi, j, hj, ?_⟩
    dsimp [x, y]
    rcases cover u with h' | h' | h'
    · rw [h'] at hle
      exact Or.inl (by linarith)
    · rw [h'] at hle
      exact Or.inr (by linarith)
    exact (hu ((mem_layer _ _).mpr h')).elim
  obtain ⟨u, -, hu, -, gu, eu⟩ := double_values h hA cover
  obtain ⟨w, -, hw, -, gw, ew⟩ := double_values (b := a) (c := c) h hB
    (fun i => by rcases cover i with he | he | he <;> tauto)
  refine ⟨m, d, ?_⟩
  suffices hm : ∀ i l t, x i = 0 → x l = d → x t = d → y l - d < y i → y i < y t → False by
    obtain ⟨v, hv⟩ := close_gap hd hx ⟨q, rfl⟩ gap hm
    exact ⟨v, hd, hv⟩
  intro i l t hi hl ht hli hit
  dsimp [x, y, d, m] at hi hl ht hli hit
  obtain ⟨hlt, hlr⟩ := bounds l (by linarith)
  obtain ⟨htt, htr⟩ := bounds t (by linarith)
  have ue : u i = u r :=
    (eu i t (by linarith) hit).trans (eu r t (by linarith) (by linarith)).symm
  have we : w p = w i :=
    (ew l p (by linarith) (by linarith) |> opp_symm.mp).trans
      (opp_symm.mp (ew l i (by linarith) (by linarith))).symm
  refine no_middle h hab cover (l := r) (m := i) (r := p) (by linarith)
    (by linarith) (by linarith) (by linarith) ?_ ?_ ?_ ?_
  · rw [gu, ue, div_self (hu _), one_add_one_eq_two]
  · rw [gu, gu, ue]
  · rw [gw, we, div_self (hw _), one_add_one_eq_two]
  · rw [gw, gw, we]

private lemma leading_sum (h : CHad H) {a b : ZMod 7} (hab : wt H a ≠ wt H b)
    (s : Finset (ZMod 7)) (l : ZMod 7)
    (he : ∀ i ∈ s, wt H b i - wt H a i = wt H b l - wt H a l)
    (hg : ∀ i ∉ s, wt H b l - wt H a l < wt H b i - wt H a i) :
    ∑ i ∈ s, red (coord H a b i l) = 0 := by
  have hlt (i) (hi : i ∉ s) : ‖coord H a b i l‖ < 1 := by
    rw [coord, ← val_pos_iff (div_ne_zero (ratio_ne h _ _ _) (ratio_ne h _ _ _)),
      val_div (ratio_ne h _ _ _) (ratio_ne h _ _ _), ratio_val h, ratio_val h]
    exact sub_pos.mpr (hg i hi)
  have hn (i) : ‖coord H a b i l‖ ≤ 1 := by
    by_cases hi : i ∈ s
    · exact (coord_unit h (he _ hi)).le
    exact (hlt _ hi).le
  have hsum : ∑ i, ratio7 H a b i = 0 := by
    have hne : b ≠ a := fun e => hab (congrArg _ e.symm)
    simpa only [ratio7, map_sum, map_div₀, ite_eq_right hne, map_zero]
      using congrArg ι (h.row_orth b a)
  rw [sum_subset (subset_univ _) (fun i _ hi => (red_eq_zero_iff (hn i)).mpr (hlt i hi)),
    ← red_sum _ _ (fun i _ => hn i)]
  simp only [coord, ← sum_div, hsum, zero_div, red_zero]

/-- Matching column multiplicities at the two ends. Let n be the leading term of b/a on the low
layer, and let f, g be the suitably normalized row quotients of the two double classes (the second
one inverted). For j ∈ R and k ∈ L we have (1+f j)/n j = -(1+g k)/n k = C. Summing C n over
L ∪ R cancels two full row sums. -/
private lemma match_sizes {L R Y : Finset (ZMod 7)} (hlr : Disjoint L R)
    (hxy : Disjoint (L ∪ R) Y) (hfull : (L ∪ R) ∪ Y = univ)
    (hL : L.Nonempty) (hR : R.Nonempty)
    (n f g : ZMod 7 → k7) (hn : ∀ i ∈ L ∪ R, n i ≠ 0)
    (hs : ∑ i ∈ L ∪ R, n i = 0) (hf : ∑ i, f i = 0) (hg : ∑ i, g i = 0)
    (hfL : ∀ i ∈ L, f i = 1) (hgR : ∀ i ∈ R, g i = 1)
    (hfY : ∀ i ∈ Y, f i = -1) (hgY : ∀ i ∈ Y, g i = -1)
    (he : ∀ j ∈ R, ∀ k ∈ L, (1 + f j) / n j = -(1 + g k) / n k) :
    L.card = R.card := by
  obtain ⟨l, hl⟩ := hL
  obtain ⟨r, hr⟩ := hR
  let C := (1 + f r) / n r
  have eqL (i) (hi : i ∈ L) : C * n i = -(1 + g i) :=
    (eq_div_iff (hn i (mem_union_left _ hi))).mp (he r hr i hi)
  have eqR (i) (hi : i ∈ R) : C * n i = 1 + f i :=
    (eq_div_iff (hn i (mem_union_right _ hi))).mp ((he r hr l hl).trans (he i hi l hl).symm)
  have hsum : ∑ i ∈ L ∪ R, C * n i = 0 := by rw [← mul_sum, hs, mul_zero]
  rw [sum_union hlr, sum_congr rfl eqL, sum_congr rfl eqR, sum_neg_distrib,
    sum_add_distrib, sum_add_distrib, sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul, mul_one, mul_one] at hsum
  rw [← hfull, sum_union hxy, sum_union hlr, sum_eq_card_nsmul hfL,
    sum_eq_card_nsmul hfY, nsmul_eq_mul, nsmul_eq_mul] at hf
  rw [← hfull, sum_union hxy, sum_union hlr, sum_eq_card_nsmul hgR,
    sum_eq_card_nsmul hgY, nsmul_eq_mul, nsmul_eq_mul] at hg
  have heq : (L.card : k7) = (R.card : k7) := by
    apply mul_left_cancel₀ ne_two_k7
    linear_combination hf - hg - hsum
  have hm := (CharP.natCast_eq_natCast k7 7).mp heq
  have hl' := card_lt_univ_of_notMem (show r ∉ L from fun h' => disjoint_left.mp hlr h' hr)
  have hr' := card_lt_univ_of_notMem (show l ∉ R from fun h' => disjoint_left.mp hlr hl h')
  rw [ZMod.card] at hl' hr'
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt hl', Nat.mod_eq_of_lt hr'] using hm

private lemma diff_nonconstant (h : CHad H) {a b : ZMod 7} (hab : wt H a ≠ wt H b) (m : ℝ) :
    ∃ j, wt H b j - wt H a j ≠ m := by
  by_contra! hall
  apply hab
  ext i
  have h' := (hall i).trans (hall 0).symm
  simp only [wt_zero h, sub_self, sub_eq_zero] at h'
  exact h'.symm

private lemma triad_balance (h : CHad H) {a b c : ZMod 7} (hab : wt H a ≠ wt H b)
    (hA : (layer H a).card = 2) (hB : (layer H b).card = 2)
    (cover : ∀ i, wt H i = wt H a ∨ wt H i = wt H b ∨ wt H i = wt H c)
    {m d v : ℝ} (hd : 0 < d)
    {L R Y : Finset (ZMod 7)} (hlr : Disjoint L R) (hxy : Disjoint (L ∪ R) Y)
    (hfull : (L ∪ R) ∪ Y = univ) (hL : L.Nonempty) (hR : R.Nonempty) (hY : Y.Nonempty)
    (low : ∀ i ∈ L, wt H b i - wt H a i = m ∧ wt H c i - wt H a i = v-d)
    (high : ∀ i ∈ R, wt H b i - wt H a i = m ∧ wt H c i - wt H a i = v)
    (third : ∀ i ∈ Y, wt H b i - wt H a i = m+d ∧ wt H c i - wt H a i = v) :
    L.card = R.card := by
  obtain ⟨l, hl⟩ := hL
  obtain ⟨r, hr⟩ := hR
  obtain ⟨t, ht⟩ := hY
  obtain ⟨u, ⟨su,-⟩, hu, -, gu, eu⟩ := double_values h hA cover
  obtain ⟨w, ⟨-,sw⟩, hw, -, gw, ew⟩ := double_values (b := a) (c := c) h hB
    (fun i => by rcases cover i with he | he | he <;> tauto)
  let n i := red (coord H a b i l)
  let f i := u i / u l
  let g i := w r / w i
  have small (i) (hi : i ∈ L ∪ R) : wt H b i - wt H a i = wt H b l - wt H a l := by
    rw [(low l hl).1]
    exact (mem_union.mp hi).elim (fun e => (low i e).1) (fun e => (high i e).1)
  have ul (i) (hi : i ∈ L) (j) (hj : j ∈ Y) : u i = -u j :=
    eu _ _ (by linarith [(low i hi).1, (third j hj).1]) (by linarith [(low i hi).2, (third j hj).2])
  have wr (i) (hi : i ∈ R) (j) (hj : j ∈ Y) : w j = -w i :=
    ew _ _ (by linarith [(high i hi).1, (third j hj).1])
      (by linarith [(high i hi).1, (third j hj).1, (high i hi).2, (third j hj).2])
  refine match_sizes hlr hxy hfull ⟨l,hl⟩ ⟨r,hr⟩ n f g
    (fun i hi => red_ne_zero_of_norm_eq_one (coord_unit h (small i hi)))
    (leading_sum h hab _ _ small ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i hi
    have hiy : i ∈ Y := (mem_union.mp (show i ∈ L ∪ R ∪ Y by rw [hfull]; simp)).resolve_left hi
    linarith [(low _ hl).1, (third i hiy).1]
  · simp only [f, ← sum_div, su, zero_div]
  · simp only [g, div_eq_mul_inv, ← mul_sum, sw, mul_zero]
  · intro i hi
    dsimp only [f]
    rw [(ul i hi t ht).trans (ul l hl t ht).symm, div_self (hu _)]
  · intro i hi
    have hi' : w i = w r := neg_injective ((wr i hi t ht).symm.trans (wr r hr t ht))
    simp [g, hi', hw]
  · intro i hi
    dsimp only [f]
    rw [opp_symm.mp (ul l hl i hi), neg_div, div_self (hu _)]
  · intro i hi
    dsimp only [g]
    rw [opp_symm.mp (wr r hr i hi), neg_div, div_self (hw _)]
  intro j hj k hk
  have hj' := small j (mem_union_right _ hj)
  have hk' := small k (mem_union_left _ hk)
  have hjk := two_gram h hab cover (hj'.trans hk'.symm) (by linarith [(high _ hj).2, (low _ hk).2])
  have uk := (ul k hk t ht).trans (ul l hl t ht).symm
  have wj := neg_injective ((wr j hj t ht).symm.trans (wr r hr t ht))
  have quot : red (coord H a b j k) = n j / n k := by
    dsimp only [n]
    rw [← red_div7 (coord_unit h hj') (coord_unit h hk')]
    congr 1
    unfold coord
    field_simp [ratio_ne h]
  rw [gu, gw, uk, wj, quot] at hjk
  have hn : n k ≠ 0 := red_ne_zero_of_norm_eq_one (coord_unit h hk')
  rw [div_eq_div_iff (red_ne_zero_of_norm_eq_one (coord_unit h hj')) hn]
  change (1 + f j) + (1 + g k) * (n j / n k) = 0 at hjk
  field_simp at hjk
  linear_combination hjk

private lemma place_pairs {L R : Finset (ZMod 7)} (hlr : Disjoint L R)
    (hl : L.card = 2) (hr : R.card = 2) :
    ∃ σ : Equiv.Perm (ZMod 7), (∀ i, (σ i = 3 ∨ σ i = 4) ↔ i ∈ L) ∧
      ∀ i, (σ i = 5 ∨ σ i = 6) ↔ i ∈ R := by
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hl
  obtain ⟨c,d,hcd,rfl⟩ := card_eq_two.mp hr
  have hac : a ≠ c := ne_of_mem_of_not_mem (mem_insert_self _ _) (show c ∉ ({a,b} : Finset _) from
    fun he => disjoint_left.mp hlr he (by simp))
  have had : a ≠ d := fun e => disjoint_left.mp hlr (show a ∈ _ by simp) (by simp [e])
  have hbc : b ≠ c := fun e => disjoint_left.mp hlr (show b ∈ _ by simp) (by simp [e])
  have hbd : b ≠ d := fun e => disjoint_left.mp hlr (show b ∈ _ by simp) (by simp [e])
  have hf : Function.Injective (![a,b,c,d] : Fin 4 → ZMod 7) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm]
  obtain ⟨σ, hs⟩ := Equiv.Perm.exists_extending_pair _ (![3,4,5,6] : Fin 4 → ZMod 7) hf
    (by intro i j; fin_cases i <;> fin_cases j <;> decide)
  have ha : σ a = 3 := hs 0
  have hb : σ b = 4 := hs 1
  have hc : σ c = 5 := hs 2
  have hd : σ d = 6 := hs 3
  refine ⟨σ, ?_, ?_⟩
  · intro i
    rw [← ha, ← hb, σ.injective.eq_iff, σ.injective.eq_iff, mem_insert, mem_singleton]
  · intro i
    rw [← hc, ← hd, σ.injective.eq_iff, σ.injective.eq_iff, mem_insert, mem_singleton]

private lemma wt_transpose (i j : ZMod 7) : wt Hᵀ i j = wt H j i := rfl

private lemma third_size (h : CHad H) (hP : ∃ i j, ‖ι (H i j)‖ ≠ 1)
    {a b c : ZMod 7}
    (cover : ∀ i, wt H i = wt H a ∨ wt H i = wt H b ∨ wt H i = wt H c)
    {Y : Finset (ZMod 7)} (hy : Y.Nonempty) {u v : ℝ}
    (hy' : ∀ i ∈ Y, wt H b i - wt H a i = u ∧ wt H c i - wt H a i = v)
    (hl : ∀ i ∉ Y, wt H b i - wt H a i < u) :
    2 ≤ Y.card ∧ Y.card ≤ 3 := by
  obtain ⟨j, hj⟩ := hy
  constructor
  · obtain ⟨i, hi, hge⟩ := wt_extreme h.transpose j j b a
    simp only [wt_transpose] at hge
    have hiy : i ∈ Y := by
      by_contra hn
      linarith [(hy' j hj).1, hl i hn]
    exact one_lt_card.mpr ⟨i, hiy, j, hj, hi⟩
  · have hpt : ∃ i j, ‖ι (Hᵀ i j)‖ ≠ 1 := by
      obtain ⟨s,t,hst⟩ := hP
      exact ⟨t,s,hst⟩
    refine le_trans (card_le_card ?_) (layer_card_le h.transpose hpt j)
    intro k hk
    rw [mem_layer]
    have diff (i) : wt H i k - wt H i j = wt H a k - wt H a j := by
      rcases cover i with e | e | e <;> rw [e] <;>
        linarith [(hy' k hk).1, (hy' k hk).2, (hy' j hj).1, (hy' j hj).2]
    have h0 : wt H 0 k = wt H 0 j := by simp [wt, h.row0]
    ext i
    rw [wt_transpose, wt_transpose]
    linarith [diff i, diff 0]

private def hasPattern (H : Matrix (ZMod 7) (ZMod 7) ℂ) : Prop :=
  ∃ (σ τ : Equiv.Perm (ZMod 7)) (α β : ZMod 7 → ℝ) (d : ℝ), 0 < d ∧
    ∀ i j, wt H i j = α i + β j + d * petrescuPattern (σ i) (τ j)

private lemma pattern_of_triad (h : CHad H) (hP : ∃ i j, ‖ι (H i j)‖ ≠ 1)
    {a b c : ZMod 7} (hab : wt H a ≠ wt H b) (hac : wt H a ≠ wt H c)
    (hbc : wt H b ≠ wt H c)
    (hA : (layer H a).card = 2) (hB : (layer H b).card = 2)
    (cover : ∀ i, wt H i = wt H a ∨ wt H i = wt H b ∨ wt H i = wt H c)
    {m d v : ℝ} (hd : 0 < d) (ht : triad (fun i => wt H b i - wt H a i - m)
      (fun i => wt H c i - wt H a i) d v) : hasPattern H := by
  let L := univ.filter fun i => wt H c i - wt H a i = v-d
  let R := univ.filter fun i => wt H b i - wt H a i = m ∧ wt H c i - wt H a i = v
  let Y := univ.filter fun i => wt H b i - wt H a i = m+d
  have low (i) (hi : i ∈ L) : wt H b i - wt H a i = m ∧ wt H c i - wt H a i = v-d := by
    have hi' := (mem_filter.mp hi).2
    exact ⟨(ht i).elim (fun e => sub_eq_zero.mp e.1) (fun e => by linarith [e.2]), hi'⟩
  have high (i) (hi : i ∈ R) : wt H b i - wt H a i = m ∧ wt H c i - wt H a i = v :=
    (mem_filter.mp hi).2
  have third (i) (hi : i ∈ Y) : wt H b i - wt H a i = m+d ∧ wt H c i - wt H a i = v := by
    have hi' := (mem_filter.mp hi).2
    exact ⟨hi', (ht i).elim (fun e => by linarith [e.1]) (fun e => e.2)⟩
  have cases3 (i) : i ∈ L ∨ i ∈ R ∨ i ∈ Y := by
    rcases ht i with ⟨e, e' | e'⟩ | ⟨e, e'⟩
    · exact Or.inl (mem_filter.mpr ⟨mem_univ _, e'⟩)
    · exact Or.inr (Or.inl (mem_filter.mpr ⟨mem_univ _, sub_eq_zero.mp e, e'⟩))
    · exact Or.inr (Or.inr (mem_filter.mpr ⟨mem_univ _, by linarith⟩))
  have hlr : Disjoint L R := disjoint_left.mpr fun i hl hr =>
    by linarith [(low _ hl).2, (high _ hr).2]
  have hxy : Disjoint (L ∪ R) Y := by
    apply disjoint_left.mpr
    intro i hi hy
    have hem := (mem_union.mp hi).elim (fun e => (low i e).1) (fun e => (high i e).1)
    linarith [(third i hy).1]
  have hfull : (L ∪ R) ∪ Y = univ := by
    ext i
    simp only [mem_union, mem_univ, iff_true, or_assoc]
    exact cases3 i
  have hL : L.Nonempty := by
    obtain ⟨i,hi⟩ := diff_nonconstant h hac v
    rcases cases3 i with e | e | e
    · exact ⟨_,e⟩
    · exact (hi (high _ e).2).elim
    · exact (hi (third _ e).2).elim
  have hR : R.Nonempty := by
    obtain ⟨i,hi⟩ := diff_nonconstant h hbc (v-d-m)
    rcases cases3 i with e | e | e
    · exact (hi (by linarith [(low i e).1,(low i e).2])).elim
    · exact ⟨_,e⟩
    · exact (hi (by linarith [(third i e).1,(third i e).2])).elim
  have hY : Y.Nonempty := by
    obtain ⟨i,hi⟩ := diff_nonconstant h hab m
    rcases cases3 i with e | e | e
    · exact (hi (low _ e).1).elim
    · exact (hi (high _ e).1).elim
    · exact ⟨_,e⟩
  have matchLR := triad_balance h hab hA hB cover hd hlr hxy hfull hL hR hY low high third
  have ys := third_size h hP cover hY third (by
    intro i hi
    rcases cases3 i with e | e | e
    · linarith [(low i e).1]
    · linarith [(high i e).1]
    exact (hi e).elim)
  have cards := congrArg Finset.card hfull
  rw [card_union_of_disjoint hxy, card_union_of_disjoint hlr, card_univ, ZMod.card] at cards
  obtain ⟨σ,hσ,hσ'⟩ := place_pairs (disjoint_layer hab) hA hB
  obtain ⟨τ,hτ,hτ'⟩ := place_pairs hlr (by omega) (by omega)
  let α i := if i ∈ layer H a then (0 : ℝ) else if i ∈ layer H b then m+d else v
  let β j := wt H a j - if j ∈ L then d else 0
  refine ⟨σ, τ, α, β, d, hd, ?_⟩
  intro i j
  simp only [α, β, petrescuPattern, hσ, hσ', hτ, hτ', mem_layer]
  have c3 : (j ∈ L ∧ j ∉ R) ∨ (j ∉ L ∧ j ∈ R) ∨ (j ∉ L ∧ j ∉ R) := by
    by_cases hj : j ∈ L
    · exact Or.inl ⟨hj, fun he => disjoint_left.mp hlr hj he⟩
    by_cases hj' : j ∈ R <;> tauto
  rcases c3 with ⟨hl,hr⟩ | ⟨hl,hr⟩ | ⟨hl,hr⟩
  · obtain ⟨e,f⟩ := low j hl
    rcases cover i with hi | hi | hi <;> simp [hi, hl, hr, hab.symm, hac.symm, hbc.symm] <;>
      linarith
  · obtain ⟨e,f⟩ := high j hr
    rcases cover i with hi | hi | hi <;> simp [hi, hl, hr, hab, hab.symm, hac.symm, hbc.symm] <;>
      linarith
  · obtain ⟨e,f⟩ := third j (((cases3 j).resolve_left hl).resolve_left hr)
    rcases cover i with hi | hi | hi <;> simp [hi, hl, hr, hab, hab.symm, hac.symm, hbc.symm] <;>
      linarith

private lemma pattern_of_doubles (h : CHad H) (hP : ∃ i j, ‖ι (H i j)‖ ≠ 1)
    {a b c : ZMod 7} (hab : wt H a ≠ wt H b) (hac : wt H a ≠ wt H c)
    (hbc : wt H b ≠ wt H c) (hA : (layer H a).card = 2) (hB : (layer H b).card = 2)
    (cover : ∀ i, wt H i = wt H a ∨ wt H i = wt H b ∨ wt H i = wt H c) :
    hasPattern H := by
  obtain ⟨p,r,q,hpq,hpr,levels,bounds,bounds'⟩ := two_levels h hab hA hB cover
  rcases lt_or_gt_of_ne hpq with hpq | hpq
  · obtain ⟨m,d,v,hd,ht⟩ := three_geometry h hP hab hA hB cover p r q hpq hpr levels bounds
    exact pattern_of_triad h hP hab hac hbc hA hB cover hd ht
  have cover' (i) : wt H i = wt H b ∨ wt H i = wt H a ∨ wt H i = wt H c := by
    rcases cover i with he | he | he <;> tauto
  obtain ⟨m,d,v,hd,ht⟩ := three_geometry h hP hab.symm hB hA cover' r p q (by linarith)
    (by linarith) (by
      intro i
      rcases levels i with hi | hi
      · left; linarith
      · right; linarith) (fun i hi => bounds' i (by linarith))
  exact pattern_of_triad h hP hab.symm hbc hac hB hA cover' hd ht

private noncomputable def countLayers (H : Matrix (ZMod 7) (ZMod 7) ℂ) :=
  (univ.image (wt H)).card

/-- The complete classification for three row classes. -/
private lemma pattern_three_rows (h : CHad H) (hP : ∃ i j, ‖ι (H i j)‖ ≠ 1)
    (hc : countLayers H = 3) : hasPattern H := by
  classical
  unfold countLayers at hc
  obtain ⟨x,y,z,hxy,hxz,hyz,he⟩ := card_eq_three.mp hc
  have hit {w} (hw : w ∈ ({x,y,z} : Finset _)) : ∃ i, wt H i = w := by
    rw [← he] at hw
    simpa using hw
  obtain ⟨a,rfl⟩ := hit (w := x) (by simp)
  obtain ⟨b,rfl⟩ := hit (w := y) (by simp)
  obtain ⟨c,rfl⟩ := hit (w := z) (by simp)
  have cov (i) : wt H i = wt H a ∨ wt H i = wt H b ∨ wt H i = wt H c := by
    have hi := mem_image_of_mem (wt H) (mem_univ i)
    simpa only [he, mem_insert, mem_singleton] using hi
  have cov' (i) : wt H i = wt H b ∨ wt H i = wt H c ∨ wt H i = wt H a := by
    exact (cov i).elim (fun hi => Or.inr (Or.inr hi)) (fun hi => hi.imp_right Or.inl)
  have cov'' (i) : wt H i = wt H c ∨ wt H i = wt H a ∨ wt H i = wt H b := by
    exact (cov' i).elim (fun hi => Or.inr (Or.inr hi)) (fun hi => hi.imp_right Or.inl)
  have ha := not_singleton_of_three h hP hxy cov
  have hb := not_singleton_of_three h hP hyz cov'
  have hz := not_singleton_of_three h hP hxz.symm cov''
  have hall : layer H a ∪ (layer H b ∪ layer H c) = univ := by
    ext i
    simp [mem_layer, cov i]
  have hn := congrArg Finset.card hall
  rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨disjoint_layer hxy,disjoint_layer hxz⟩),
    card_union_of_disjoint (disjoint_layer hyz), card_univ, ZMod.card] at hn
  by_cases ca : (layer H a).card = 2
  · by_cases cb : (layer H b).card = 2
    · exact pattern_of_doubles h hP hxy hxz hyz ca cb cov
    exact pattern_of_doubles h hP hxz.symm hyz.symm hxy (by omega) ca cov''
  exact pattern_of_doubles h hP hyz hxy.symm hxz.symm (by omega) (by omega) cov'

private lemma pattern_transpose (ht : hasPattern Hᵀ) : hasPattern H := by
  obtain ⟨σ, τ, α, β, d, hd, he⟩ := ht
  refine ⟨τ, σ, β, α, d, hd, fun i j => ?_⟩
  have it := he j i
  rw [wt_transpose, add_comm (α j)] at it
  simpa only [petrescuPattern, and_comm] using it


/-- A table with four classes, two of which are singleton classes. The exact multiplicities of
the classes y, z are no longer needed here. -/
private structure Ends4 (H : Matrix (ZMod 7) (ZMod 7) ℂ) (a b y z : ZMod 7) : Prop where
  mat : CHad H
  diff : wt H a ≠ wt H b
  cov : ∀ i, i = a ∨ i = b ∨ wt H i = wt H y ∨ wt H i = wt H z
  ay : wt H a ≠ wt H y
  az : wt H a ≠ wt H z
  by' : wt H b ≠ wt H y
  bz : wt H b ≠ wt H z
  yz : wt H y ≠ wt H z

variable {a b y z : ZMod 7}

private lemma Ends4.swap (f : Ends4 H a b y z) : Ends4 H b a y z :=
  ⟨f.mat,f.diff.symm,fun i => by have := f.cov i; tauto,f.by',f.bz,f.ay,f.az,f.yz⟩

private lemma Ends4.rev (f : Ends4 H a b y z) : Ends4 H a b z y :=
  ⟨f.mat,f.diff,fun i => by have := f.cov i; tauto,f.az,f.ay,f.bz,f.by',f.yz.symm⟩

private noncomputable def gap (H : Matrix (ZMod 7) (ZMod 7) ℂ) (b a j : ZMod 7) :=
  wt H b j - wt H a j

private lemma Ends4.slope (f : Ends4 H a b y z) {i j : ZMod 7}
    (hd : gap H b a i < gap H b a j) :
    (wt H b j - wt H b i ≤ wt H y j - wt H y i ∨
      wt H b j - wt H b i ≤ wt H z j - wt H z i) ∧
    (wt H y j - wt H y i ≤ wt H a j - wt H a i ∨
      wt H z j - wt H z i ≤ wt H a j - wt H a i) := by
  unfold gap at hd
  constructor
  · obtain ⟨c,hc,e⟩ := wt_extreme f.mat a b j i
    rcases f.cov c with rfl | rfl | he | he
    · linarith
    · contradiction
    · left; rw [he] at e; linarith
    · right; rw [he] at e; linarith
  · obtain ⟨c,hc,e⟩ := wt_extreme f.mat b a i j
    rcases f.cov c with rfl | rfl | he | he
    · contradiction
    · linarith
    · left; rw [he] at e; linarith
    · right; rw [he] at e; linarith

private lemma Ends4.rising (f : Ends4 H a b y z) {i j : ZMod 7}
    (hd : gap H b a i ≠ gap H b a j) (hs : gap H y z i ≤ gap H y z j) :
    gap H y z i < gap H y z j ∧ gap H y a i ≤ gap H y a j ∧ gap H b z i ≤ gap H b z j ∧
      (gap H b a i < gap H b a j → gap H y a i < gap H y a j ∧ gap H b z i < gap H b z j) := by
  rcases lt_or_gt_of_ne hd with h | h
  · have h' := f.slope h
    unfold gap at *
    grind only
  have h' := f.swap.slope (i := i) (j := j) (by unfold gap at *; linarith)
  unfold gap at *
  grind only

/-- The global lowest layer of a row quotient. -/
private noncomputable def floorSet (H : Matrix (ZMod 7) (ZMod 7) ℂ) (c d : ZMod 7) :=
  univ.filter fun i => ∀ j, gap H c d i ≤ gap H c d j

private lemma floor_mem {c d i : ZMod 7} :
    i ∈ floorSet H c d ↔ ∀ j, gap H c d i ≤ gap H c d j := by simp [floorSet]

private lemma floor_bound (h : CHad H) (c d : ZMod 7) : 2 ≤ (floorSet H c d).card := by
  obtain ⟨i, -, hi⟩ := exists_min_image univ (gap H c d) univ_nonempty
  obtain ⟨j,hj,e⟩ := wt_extreme h.transpose d i d c
  simp only [wt_transpose] at e
  have hle : gap H c d j ≤ gap H c d i := by unfold gap; linarith
  exact one_lt_card.mpr ⟨i, floor_mem.mpr fun k => hi k (mem_univ k),
    j, floor_mem.mpr fun k => hle.trans (hi k (mem_univ k)), hj.symm⟩

private lemma floor_cross {a b c d : ZMod 7} (h : CHad H)
    (hap : wt H a ≠ wt H b) (he : floorSet H b a = {c,d}) (hne : c ≠ d) :
    red (coord H a b c d) = -1 := by
  have hc : c ∈ floorSet H b a := he.symm ▸ (show c ∈ ({c,d} : Finset _) by simp)
  have hd : d ∈ floorSet H b a := he.symm ▸ (show d ∈ ({c,d} : Finset _) by simp)
  have hu := leading_sum h hap _ d (fun i hi =>
    le_antisymm (floor_mem.mp hi d) (floor_mem.mp hd i)) (by
      intro i hi
      exact lt_of_not_ge (fun en => hi (floor_mem.mpr fun j => le_trans en (floor_mem.mp hd j))))
  rw [he,sum_pair hne,show coord H a b d d = 1 from div_self (ratio_ne h _ _ _),red_one] at hu
  exact eq_neg_of_add_eq_zero_left hu


private lemma pairRatios (h : CHad H) {i j : ZMod 7} (hij : i ≠ j)
    (he : wt Hᵀ i = wt Hᵀ j) :
    ∃ u : ZMod 7 → k7, (∀ s, u s ≠ 0) ∧ (∑ s, u s) = 0 ∧ (∑ s, (u s)⁻¹) = 0 ∧
    ∀ r s, wt H r ≠ wt H s → floorSet H s r = {i,j} → u s = -u r := by
  let u := fun s => red (ratio7 Hᵀ j i s)
  have hi := (mem_layer j i).mpr he
  have hn (s) := ratio_unit h.transpose hi s
  have hnz (s) : u s ≠ 0 := red_ne_zero_of_norm_eq_one (hn s)
  refine ⟨u, hnz, row_red_sum h.transpose hi hij, ?_, ?_⟩
  · rw [← row_red_sum h.transpose ((mem_layer _ _).mpr he.symm) hij.symm]
    exact sum_congr rfl fun x _ => by
      rw [show u x = _ from rfl, ← red_inv (hn x)]
      simp [ratio7]
  intro r s hrs hfloor
  have hcr := floor_cross h hrs hfloor hij
  have hq : coord H r s i j = ratio7 Hᵀ j i s / ratio7 Hᵀ j i r := by
    simp only [coord, ratio7, transpose_apply, div_eq_mul_inv, _root_.mul_inv_rev, inv_inv]
    ring
  rw [hq, red_div7 (hn s) (hn r)] at hcr
  simpa [u] using (div_eq_iff (hnz r)).mp hcr

/-- If six terms all equal ±t, so does the seventh. Hence the two signs cannot both occur. -/
private lemma six_signs (u : ZMod 7 → k7) (hn : ∀ i, u i ≠ 0)
    (hs : (∑ i, u i) = 0) (ht : (∑ i, (u i)⁻¹) = 0) {i j e : ZMod 7}
    (ho : u i = -u j) (he : ∀ k, k ≠ e → (u k)^2 = (u j)^2) : False := by
  have hv : (u e)^2 = (u j)^2 := by
    have hzero : ∑ k, (u k - (u j)^2 * (u k)⁻¹) = 0 := by
      rw [sum_sub_distrib, ← mul_sum, hs, ht, mul_zero, sub_zero]
    rw [sum_eq_single e] at hzero
    · field_simp [hn] at hzero
      simpa [sub_eq_zero] using hzero
    · intro k _ hke
      field_simp [hn]
      simp [he k hke]
    · simp
  obtain ⟨l,hl⟩ := isolated_value u hn hs ht
  have hsq : (u l)^2 = (u j)^2 := if e' : l = e then e' ▸ hv else he l e'
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ hsq with e' | e'
  · exact hl i (by rw [e', ho, neg_neg])
  · exact hl j e'



private lemma Ends4.no_two (f : Ends4 H a b y z) {i j : ZMod 7}
    (hij : i ≠ j) (he : wt Hᵀ i = wt Hᵀ j)
    (hk : floorSet H y z = {i,j})
    (hx : floorSet H y a = {i,j} ∨ floorSet H b z = {i,j}) : False := by
  obtain ⟨u,hn,hs,ht,hm⟩ := pairRatios f.mat hij he
  have hy (k) (hky : wt H k = wt H y) : u k = -u z := by
    apply hm z k (by rw [hky]; exact f.yz.symm)
    simpa [floorSet,gap,hky] using hk
  have he' := hy y rfl
  have hz (k) (hkz : wt H k = wt H z) : u k = u z := by
    have ek := hm k y (by rw [hkz]; exact f.yz.symm) (by
      simpa [floorSet,gap,hkz] using hk)
    exact neg_injective (ek.symm.trans he')
  rcases hx with ha | hb
  · have e := hm a y f.ay ha
    apply six_signs u hn hs ht (e := b) he'
    intro k hkb
    rcases f.cov k with rfl | rfl | hky | hkz
    · rw [neg_injective (e.symm.trans he')]
    · contradiction
    · rw [hy k hky, neg_sq]
    · rw [hz k hkz]
  · have e := hm z b f.bz.symm hb
    apply six_signs u hn hs ht (e := a) he'
    intro k hka
    rcases f.cov k with rfl | rfl | hky | hkz
    · contradiction
    · rw [e, neg_sq]
    · rw [hy k hky, neg_sq]
    · rw [hz k hkz]

private lemma Ends4.equal_cols (f : Ends4 H a b y z) {i j : ZMod 7}
    (hx : gap H b a i = gap H b a j)
    (hy : gap H y a i = gap H y a j)
    (hz : gap H b z i = gap H b z j) : wt Hᵀ i = wt Hᵀ j := by
  unfold gap at *
  have diff (s) : wt H s i - wt H s j = wt H a i - wt H a j := by
    rcases f.cov s with rfl | rfl | hs | hs
    · rfl
    · linarith
    · rw [hs]; linarith
    · rw [hs]; linarith
  have h₀ : wt H 0 i = wt H 0 j := by simp [wt, f.mat.row0]
  ext s
  rw [wt_transpose, wt_transpose]
  linarith [diff s, diff 0]

private lemma Ends4.short (f : Ends4 H a b y z) (E : Finset (ZMod 7)) (hE : E.card ≤ 3)
    (hx : ∀ i ∈ E, ∀ j ∈ E, gap H b a i = gap H b a j)
    (hI : floorSet H y a ⊆ E) (hJ : floorSet H b z ⊆ E) (hK : floorSet H y z ⊆ E) :
    E.card = 3 ∧ ∀ i ∈ E, ∀ j ∈ E, wt Hᵀ i = wt Hᵀ j := by
  let I := floorSet H y a
  let J := floorSet H b z
  let K := floorSet H y z
  have ci : 2 ≤ I.card := floor_bound f.mat _ _
  have cj : 2 ≤ J.card := floor_bound f.mat _ _
  have ck : 2 ≤ K.card := floor_bound f.mat _ _
  have cu := card_le_card (union_subset hI hJ)
  change (I ∪ J).card ≤ E.card at cu
  have ciu := card_union_add_card_inter I J
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (I ∩ J).card by omega)
  obtain ⟨hi,hj⟩ := mem_inter.mp hk

  have sub : K ⊆ I ∩ J := by
    intro l hl
    have u := hx k (hI hi) l (hK hl)
    have v := floor_mem.mp hi l
    have w := floor_mem.mp hj l
    have e := floor_mem.mp hl k
    unfold gap at u v w e
    apply mem_inter.mpr
    exact ⟨floor_mem.mpr fun t => le_trans (b := gap H y a k) (by unfold gap; linarith)
      (floor_mem.mp hi t), floor_mem.mpr fun t => le_trans (b := gap H b z k)
        (by unfold gap; linarith) (floor_mem.mp hj t)⟩
  have cols (i) (hi : i ∈ K) (j) (hj : j ∈ K) : wt Hᵀ i = wt Hᵀ j := by
    obtain ⟨ai,bi⟩ := mem_inter.mp (sub hi)
    obtain ⟨aj,bj⟩ := mem_inter.mp (sub hj)
    exact f.equal_cols (hx i (hK hi) j (hK hj))
      (le_antisymm (floor_mem.mp ai j) (floor_mem.mp aj i))
      (le_antisymm (floor_mem.mp bi j) (floor_mem.mp bj i))
  have cK : 3 ≤ K.card := by
    by_contra! hlt
    obtain ⟨i,j,hij,ee⟩ := card_eq_two.mp (show K.card = 2 by omega)
    have h1 := card_le_card sub
    have h2 : K ⊆ I := sub.trans inter_subset_left
    have h3 : K ⊆ J := sub.trans inter_subset_right
    have h4 := card_le_card (show I ⊆ E from hI)
    have h5 := card_le_card (show J ⊆ E from hJ)
    have h6 : (I ∩ J).card < 3 := by
      by_contra! h'
      have ci' := card_le_card (show I ∩ J ⊆ I from inter_subset_left)
      have ei : I = E := eq_of_subset_of_card_le hI (by omega)
      have ej : J = E := eq_of_subset_of_card_le hJ (by have := card_le_card (show I ∩ J ⊆ J from inter_subset_right); omega)
      have rev : E ⊆ K := by
        intro t ht
        have him : i ∈ K := by rw [ee]; simp
        have u := hx t ht i (hK him)
        have v := floor_mem.mp (show t ∈ I from ei.symm ▸ ht) i
        have w := floor_mem.mp (show t ∈ J from ej.symm ▸ ht) i
        apply floor_mem.mpr
        intro q
        have r := floor_mem.mp him q
        unfold gap at u v w r ⊢
        linarith
      have := card_le_card rev
      omega
    apply f.no_two hij (cols i (by rw [ee]; simp) j (by rw [ee]; simp)) ee
    by_cases e : I.card ≤ K.card
    · exact Or.inl ((eq_of_subset_of_card_le h2 e).symm.trans ee)
    · exact Or.inr ((eq_of_subset_of_card_le h3 (by omega)).symm.trans ee)
  have e : K = E := eq_of_subset_of_card_le hK (by omega)
  rw [e] at cols cK
  exact ⟨by omega,cols⟩



/-- The order is measured by y−z. p is a column in the initial segment and q is the next column
with a different x. -/
private structure First4 (H : Matrix (ZMod 7) (ZMod 7) ℂ) (a b y z p q : ZMod 7)
    (E : Finset (ZMod 7)) : Prop where
  start : p ∈ E
  next : gap H b a p ≠ gap H b a q
  same : ∀ i ∈ E, gap H b a p = gap H b a i
  low : ∀ i ∈ E, gap H y z i < gap H y z q
  high : ∀ i ∉ E, gap H y z q ≤ gap H y z i

private lemma Ends4.first (f : Ends4 H a b y z) : ∃ p q E, First4 H a b y z p q E := by
  obtain ⟨p,-,hp⟩ := exists_min_image univ (gap H y z) univ_nonempty
  obtain ⟨t,ht⟩ := diff_nonconstant f.mat f.diff (gap H b a p)
  let D := univ.filter fun j => gap H b a p ≠ gap H b a j
  have hd : t ∈ D := mem_filter.mpr ⟨mem_univ _, Ne.symm ht⟩
  obtain ⟨q,hq,hm⟩ := exists_min_image D (gap H y z) ⟨t,hd⟩
  have hq' := (mem_filter.mp hq).2
  have lt := (f.rising hq' (hp q (mem_univ q))).1
  refine ⟨p,q,univ.filter (fun i => gap H y z i < gap H y z q),
    mem_filter.mpr ⟨mem_univ _,lt⟩, hq', ?_, fun i hi => (mem_filter.mp hi).2, ?_⟩
  · intro i hi
    by_contra hne
    exact (mem_filter.mp hi).2.not_ge (hm i (mem_filter.mpr ⟨mem_univ _,hne⟩))
  · exact fun i hi => not_lt.mp fun hlt => hi (mem_filter.mpr ⟨mem_univ _,hlt⟩)

variable {p q : ZMod 7} {E : Finset (ZMod 7)}

private lemma First4.swap (e : First4 H a b y z p q E) : First4 H b a y z p q E :=
  ⟨e.start, fun h => e.next (by unfold gap at *; linarith), fun i hi => by
    have := e.same i hi
    unfold gap at *
    linarith, e.low, e.high⟩

private lemma Ends4.bounds (f : Ends4 H a b y z) (e : First4 H a b y z p q E)
    (hpos : gap H b a p < gap H b a q) (i : ZMod 7) (hi : i ∉ E) :
    gap H y a p < gap H y a i ∧ gap H b z p < gap H b z i := by
  by_cases hiq : gap H b a q = gap H b a i
  · have hx := hpos.trans_eq hiq
    exact (f.rising hx.ne ((e.low _ e.start).le.trans (e.high _ hi))).2.2.2 hx
  have h₁ := (f.rising e.next (e.low _ e.start).le).2.2.2 hpos
  have h₂ := (f.rising hiq (e.high i hi)).2
  exact ⟨h₁.1.trans_le h₂.1, h₁.2.trans_le h₂.2.1⟩

private lemma Ends4.endpoint (f : Ends4 H a b y z) (e : First4 H a b y z p q E)
    (hpos : gap H b a p < gap H b a q) (hc : E.card ≤ 3) :
    E.card = 3 ∧ ∀ i ∈ E, ∀ j ∈ E, wt Hᵀ i = wt Hᵀ j := by
  apply f.short E hc (fun i hi j hj => (e.same i hi).symm.trans (e.same j hj))
  · exact fun i hi => Classical.byContradiction fun hn => (f.bounds e hpos i hn).1.not_ge (floor_mem.mp hi p)
  · exact fun i hi => Classical.byContradiction fun hn => (f.bounds e hpos i hn).2.not_ge (floor_mem.mp hi p)
  · exact fun i hi => Classical.byContradiction fun hn =>
      ((e.low _ e.start).trans_le (e.high i hn)).not_ge (floor_mem.mp hi p)

private lemma Ends4.short_first (f : Ends4 H a b y z) (e : First4 H a b y z p q E)
    (hc : E.card ≤ 3) : E.card = 3 ∧ ∀ i ∈ E, ∀ j ∈ E, wt Hᵀ i = wt Hᵀ j := by
  rcases lt_or_gt_of_ne e.next with h | h
  · exact f.endpoint e h hc
  exact f.swap.endpoint e.swap (by unfold gap at *; linarith) hc



private lemma Ends4.cut (f : Ends4 H a b y z) (hP : ∃ i j, ‖ι (H i j)‖ ≠ 1)
    (e : First4 H a b y z p q E) (hc : E.card ≤ 3)
    (hl : ∀ j ∉ E, gap H b a p < gap H b a j) : False := by
  classical
  have cols := (f.short_first e hc).2
  let U := univ.filter fun i => i = b ∨ wt H i = wt H y
  have hb : b ∈ U := by simp [U]
  have ha : a ∉ U := by
    simp [U, f.ay, show a ≠ b from fun he => f.diff (congrArg _ he)]
  have hPT : ∃ i j, ‖ι (Hᵀ i j)‖ ≠ 1 := by
    obtain ⟨i,j,hij⟩ := hP
    exact ⟨j,i,hij⟩
  obtain ⟨r,hr,s,hs,j,hj,hval⟩ := class_cut f.mat.transpose hPT p U ⟨_,hb⟩ ha
  have hj' : j ∉ E := fun hmem => hj ((mem_layer _ _).mpr (cols j hmem p e.start))
  have h₁ := hl j hj'
  have h₂ := (f.rising h₁.ne ((e.low _ e.start).le.trans (e.high _ hj'))).2.2.2 h₁
  have h₃ := (e.low _ e.start).trans_le (e.high j hj')
  have hu : wt H r = wt H b ∨ wt H r = wt H y :=
    ((mem_filter.mp hr).2).imp_left (congrArg _)
  have hv : wt H s = wt H a ∨ wt H s = wt H z := by
    rcases f.cov s with he | he | he | he
    · exact Or.inl (congrArg _ he)
    · exact (hs (mem_filter.mpr ⟨mem_univ _, Or.inl he⟩)).elim
    · exact (hs (mem_filter.mpr ⟨mem_univ _, Or.inr he⟩)).elim
    · exact Or.inr he
  simp only [wt_transpose] at hval
  unfold gap at h₁ h₂ h₃
  rcases hu with hu | hu <;> rcases hv with hv | hv <;> rw [hu,hv] at hval <;> linarith

variable {r s : ZMod 7} {F : Finset (ZMod 7)}

private lemma First4.separated (e : First4 H a b y z p q E)
    (d : First4 H a b z y r s F) : Disjoint E F := by
  apply disjoint_left.mpr
  intro i hi hj
  have eq : gap H b a p = gap H b a r := (e.same i hi).trans (d.same i hj).symm
  have hq : q ∉ F := fun hq => e.next (eq.trans (d.same q hq))
  have h1 := e.low i hi
  have h2 := (d.low i hj).trans_le (d.high q hq)
  unfold gap at h1 h2
  linarith

private lemma rim (h : CHad H) (hc : (E ∪ F)ᶜ.card ≤ 1)
    (e : First4 H a b y z p q E) (d : First4 H a b z y r s F)
    (hpr : gap H b a p ≤ gap H b a r) (j) : gap H b a p ≤ gap H b a j := by
  by_contra! hj
  have hs : floorSet H b a ⊆ (E ∪ F)ᶜ := by
    intro i hi
    apply mem_compl.mpr
    intro h
    have he := (floor_mem.mp hi j).trans_lt hj
    rcases mem_union.mp h with he' | he'
    · exact he.ne (e.same i he').symm
    · exact he.not_ge (hpr.trans_eq (d.same i he'))
  have hl := (floor_bound h b a).trans (card_le_card hs)
  omega

private lemma Ends4.opposite (f : Ends4 H a b y z) (hP : ∃ i j, ‖ι (H i j)‖ ≠ 1)
    (e : First4 H a b y z p q E) (d : First4 H a b z y r s F)
    (hpr : gap H b a p ≤ gap H b a r) (he : E.card ≤ 3)
    (hc : (E ∪ F)ᶜ.card ≤ 1) : False := by
  have lt : gap H b a p < gap H b a q := lt_of_le_of_ne (rim f.mat hc e d hpr q) e.next
  have hsq : gap H b a p < gap H b a r := by
    apply lt_of_le_of_ne hpr
    intro eq
    have h' := rim f.mat hc e.swap d.swap (by unfold gap at *; linarith) q
    unfold gap at h' lt
    linarith
  apply f.cut hP e he
  intro j hj
  apply lt_of_le_of_ne (rim f.mat hc e d hpr j)
  intro hje
  have hjf : j ∉ F := fun h => hsq.ne (hje.trans (d.same j h).symm)
  have hqf : q ∉ F := by
    intro hq
    have h₁ := (d.low q hq).trans_le (d.high j hjf)
    have h₂ := e.high j hj
    have h₃ := (f.rising (show gap H b a q ≠ gap H b a j from
      fun heq => e.next (hje.trans heq.symm)) h₂).1
    unfold gap at h₁ h₃
    linarith
  have hqe : q ∉ E := fun h => e.next (e.same q h)
  have hjq := card_le_one.mp hc j (mem_compl.mpr (by simp [hj,hjf] : j ∉ E ∪ F))
    q (mem_compl.mpr (by simp [hqe,hqf] : q ∉ E ∪ F))
  exact e.next (hjq ▸ hje)

private lemma Ends4.false (f : Ends4 H a b y z) (hP : ∃ i j, ‖ι (H i j)‖ ≠ 1) : False := by
  obtain ⟨p,q,E,e⟩ := f.first
  obtain ⟨r,s,F,d⟩ := f.rev.first
  have c := card_le_univ (E ∪ F)
  rw [card_union_of_disjoint (e.separated d), ZMod.card] at c
  have hl : 3 ≤ E.card := le_of_not_gt fun h => h.ne (f.short_first e h.le).1
  have hr : 3 ≤ F.card := le_of_not_gt fun h => h.ne (f.rev.short_first d h.le).1
  have hc : (E ∪ F)ᶜ.card ≤ 1 := by
    rw [card_compl, ZMod.card,card_union_of_disjoint (e.separated d)]
    omega
  have hs : (F ∪ E)ᶜ.card ≤ 1 := by rwa [union_comm]
  rcases le_total (gap H b a p) (gap H b a r) with h | h
  · by_cases he : E.card ≤ 3
    · exact f.opposite hP e d h he hc
    exact f.rev.swap.opposite hP d.swap e.swap (by unfold gap at h ⊢; linarith) (by omega) hs
  · by_cases he : F.card ≤ 3
    · exact f.rev.opposite hP d e h he hs
    exact f.swap.opposite hP e.swap d.swap (by unfold gap at h ⊢; linarith) (by omega) hc



private lemma many_rows (hm : 3 < countLayers H) (x y z : ZMod 7)
    (cov : ∀ i, wt H i = wt H x ∨ wt H i = wt H y ∨ wt H i = wt H z) : False := by
  classical
  have hs : univ.image (wt H) ⊆ {wt H x,wt H y,wt H z} := by
    intro t ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    simpa only [mem_insert,mem_singleton] using cov i
  apply hm.not_ge
  apply (card_le_card hs).trans
  exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
    (by simp)))

/-- As soon as a triple class occurs together with another multiple class, there are at most two
singleton rows, a case already covered by the contradiction above. -/
private lemma triple_outside (h : CHad H) (hP : ∃ i j, ‖ι (H i j)‖ ≠ 1)
    (hm : 3 < countLayers H) (hz : (layer H z).card = 3)
    (i j : ZMod 7) (hi : i ∉ layer H z) (hj : j ∉ layer H z) (hne : i ≠ j) :
    wt H i ≠ wt H j := by
  intro eq
  have hc : ((layer H z ∪ {i,j})ᶜ).card = 2 := by
    rw [card_compl, ZMod.card, card_union_of_disjoint (by
      rw [disjoint_right]; simp [hi,hj]), hz, card_eq_two.mpr ⟨i,j,hne,rfl⟩]
  obtain ⟨a,b,_,hab⟩ := card_eq_two.mp hc
  have cov (k) : k = a ∨ k = b ∨ wt H k = wt H i ∨ wt H k = wt H z := by
    by_cases hk : k ∈ layer H z ∪ {i,j}
    · simp only [mem_union, mem_insert, mem_singleton, mem_layer] at hk
      grind only
    have hk' := mem_compl.mpr hk
    rw [hab,mem_insert,mem_singleton] at hk'
    exact hk'.imp_right Or.inl
  have hyz : wt H i ≠ wt H z := mt (mem_layer _ _).mpr hi
  have de : wt H a ≠ wt H b := fun e => many_rows hm a i z fun k => by
    have := cov k
    grind only
  have ay : wt H a ≠ wt H i := fun e => many_rows hm b i z fun k => by
    have := cov k
    grind only
  have az : wt H a ≠ wt H z := fun e => many_rows hm b i z fun k => by
    have := cov k
    grind only
  have by' : wt H b ≠ wt H i := fun e => many_rows hm a i z fun k => by
    have := cov k
    grind only
  have bz : wt H b ≠ wt H z := fun e => many_rows hm a i z fun k => by
    have := cov k
    grind only
  exact Ends4.false ⟨h,de,cov,ay,az,by',bz,hyz⟩ hP


/-- The residue map on units extends to a multiplicative leading term on all nonzero elements.
Injectivity of divisible abelian groups avoids any assumption of discreteness of the value
group. -/
private lemma all_leads : ∃ L : ℂ_[7] →*₀ k7, ∀ x : ℂ_[7], ‖x‖ = 1 → L x = red x := by
  classical
  have hdiv (u : Additive k7ˣ) (n : ℕ) (hn : n ≠ 0) :
      ∃ v : Additive k7ˣ, n • v = u := by
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (u.toMul : k7) (Nat.pos_of_ne_zero hn)
    have hnz : z ≠ 0 := by
      rintro rfl
      exact u.toMul.ne_zero (hz.symm.trans (zero_pow hn))
    refine ⟨Additive.ofMul (Units.mk0 z hnz), ?_⟩
    apply Additive.toMul.injective
    apply Units.ext
    simpa using hz
  let _ : DivisibleBy (Additive k7ˣ) ℕ :=
    ⟨fun u n => if h : n = 0 then 0 else (hdiv u n h).choose,
      fun _ => dite_eq_left rfl, fun {n} u hn => by rw [dite_eq_right hn]; exact (hdiv u n hn).choose_spec⟩
  let _ : DivisibleBy (Additive k7ˣ) ℤ := AddGroup.divisibleByIntOfDivisibleByNat _
  let i : (↥𝓞_ℂ_[7])ˣ →* ℂ_[7]ˣ := Units.map (𝓞_ℂ_[7]).subtype.toMonoidHom
  let r : (↥𝓞_ℂ_[7])ˣ →* k7ˣ := Units.map (IsLocalRing.residue 𝓞_ℂ_[7]).toMonoidHom
  have hi : Function.Injective i := Units.map_injective (fun _ _ h => Subtype.ext h)
  obtain ⟨l,hl⟩ := (Module.Baer.of_divisible (Additive k7ˣ)).injective.out
    (MonoidHom.toAdditive i).toIntLinearMap (fun _ _ h => hi h)
    (MonoidHom.toAdditive r).toIntLinearMap
  let f : ℂ_[7]ˣ →* k7ˣ := MonoidHom.toAdditive.symm l.toAddMonoidHom
  let L := (WithZero.lift' (Units.coeHom k7 |>.comp f)).comp
    (WithZero.withZeroUnitsEquiv (G := ℂ_[7])).symm.toMonoidWithZeroHom
  refine ⟨L, fun x hx => ?_⟩
  let a : ↥𝓞_ℂ_[7] := ⟨x,(mem_integers_iff _).mpr hx.le⟩
  let u := ((isUnit_iff_norm_eq_one a).mpr hx).unit
  have h₁ : f (i u) = r u := hl (Additive.ofMul u)
  have h₂ : L ((i u : ℂ_[7]ˣ) : ℂ_[7]) = ((f (i u) : k7ˣ) : k7) := by
    change L (WithZero.withZeroUnitsEquiv (↑(i u) : WithZero ℂ_[7]ˣ)) = _
    unfold L
    rw [MonoidWithZeroHom.comp_apply, MulEquiv.coe_toMonoidWithZeroHom,
      MulEquiv.symm_apply_apply]
    rfl
  rw [h₁] at h₂
  exact h₂.trans (red_coe a).symm


private noncomputable def change7 (H : Matrix (ZMod 7) (ZMod 7) ℂ)
    (z a p q : ZMod 7) := gap H a z p - gap H a z q

private lemma change_sub (H : Matrix (ZMod 7) (ZMod 7) ℂ) (z a p q r : ZMod 7) :
    change7 H z a r p = change7 H z a r q - change7 H z a p q := by
  unfold change7
  ring

private lemma change_rev (H : Matrix (ZMod 7) (ZMod 7) ℂ) (z a p q : ZMod 7) :
    change7 H z a q p = -change7 H z a p q := by unfold change7; ring

private structure LeadTable (H : Matrix (ZMod 7) (ZMod 7) ℂ) (T : ZMod 7 → ZMod 7 → k7)
    : Prop where
  nz : ∀ i j, T i j ≠ 0
  unit : ∀ i j, wt Hᵀ i = wt Hᵀ j → ∀ s, T s i / T s j = red (ratio7 Hᵀ j i s)
  peak : ∀ (z p q : ZMod 7) (m : ℝ) (D : Finset (ZMod 7)), 0 < m →
    D.Nonempty → (∀ i ∈ D, change7 H z i p q = m) →
    (∀ i ∉ D, change7 H z i p q < m) → ∑ i ∈ D, T i q / T i p = 0

private lemma lead_table_exists (h : CHad H) : ∃ T, LeadTable H T := by
  obtain ⟨L,hL⟩ := all_leads
  let T := fun i j => L (ι (H i j))
  have tn (i j) : T i j ≠ 0 := (map_ne_zero L).mpr (phase_ne h _ _)
  refine ⟨T,tn,?_,?_⟩
  · intro i j he s
    rw [← hL _ (ratio_unit h.transpose ((mem_layer _ _).mpr he) s)]
    simp [T,ratio7]
  intro z p q m D hm hD he hg
  obtain ⟨i,hi⟩ := hD
  have ei := he i hi
  have hne : wt Hᵀ p ≠ wt Hᵀ q := by
    intro hwt
    have eq (s) : wt H s p = wt H s q := congrFun hwt s
    simp [change7,gap,eq] at ei
    linarith
  have hs := leading_sum h.transpose hne D i (by
    intro j hj
    have hj' := he j hj
    simp only [change7,gap,wt_transpose] at ei hj' ⊢
    linarith) (by
    intro j hj
    have hj' := hg j hj
    simp only [change7,gap,wt_transpose] at ei hj' ⊢
    linarith)
  have hu (j) (hj : j ∈ D) :
      red (coord Hᵀ p q j i) = (T j q / T j p) / (T i q / T i p) := by
    rw [← hL _ (coord_unit h.transpose (by
      have hj' := he j hj
      simp only [change7,gap,wt_transpose] at ei hj' ⊢
      linarith))]
    simp [coord, ratio7,T]
  rw [sum_congr rfl hu, ← sum_div] at hs
  exact (div_eq_zero_iff.mp hs).resolve_right (div_ne_zero (tn _ _) (tn _ _))

private def tied4 (x y u v : ℝ) : Prop :=
  (0 < x → x ≤ y ∨ x ≤ u ∨ x ≤ v) ∧ (0 < y → y ≤ x ∨ y ≤ u ∨ y ≤ v) ∧
  (0 < u → u ≤ x ∨ u ≤ y ∨ u ≤ v) ∧ (0 < v → v ≤ x ∨ v ≤ y ∨ v ≤ u) ∧
  (x < 0 → y ≤ x ∨ u ≤ x ∨ v ≤ x) ∧ (y < 0 → x ≤ y ∨ u ≤ y ∨ v ≤ y) ∧
  (u < 0 → x ≤ u ∨ y ≤ u ∨ v ≤ u) ∧ (v < 0 → x ≤ v ∨ y ≤ v ∨ u ≤ v)

private structure Out4 (H : Matrix (ZMod 7) (ZMod 7) ℂ) (z a b c d : ZMod 7) : Prop where
  mat : CHad H
  cov : ∀ i, i = a ∨ i = b ∨ i = c ∨ i = d ∨ wt H i = wt H z
  ab : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  bc : b ≠ c
  bd : b ≠ d
  cd : c ≠ d

variable {c d : ZMod 7} {T : ZMod 7 → ZMod 7 → k7}

private lemma Out4.flip (o : Out4 H z a b c d) : Out4 H z c d a b :=
  ⟨o.mat,fun i => by have := o.cov i; grind only,o.cd,o.ac.symm,o.bc.symm,o.ad.symm,
    o.bd.symm,o.ab⟩

private lemma Out4.swap (o : Out4 H z a b c d) : Out4 H z b a c d :=
  ⟨o.mat,fun i => by have := o.cov i; grind only,o.ab.symm,o.bc,o.bd,o.ac,o.ad,o.cd⟩

private lemma Out4.more (o : Out4 H z a b c d) (p q) (he : 0 < change7 H z a p q) :
    change7 H z a p q ≤ change7 H z b p q ∨ change7 H z a p q ≤ change7 H z c p q ∨
      change7 H z a p q ≤ change7 H z d p q := by
  obtain ⟨i, hi, hle⟩ := wt_extreme o.mat z a p q
  change change7 H z a p q ≤ change7 H z i p q at hle
  rcases o.cov i with e | rfl | rfl | rfl | e
  · contradiction
  · exact Or.inl hle
  · exact Or.inr (Or.inl hle)
  · exact Or.inr (Or.inr hle)
  simp [change7,gap,e] at hle
  unfold change7 gap at he
  linarith

private lemma Out4.tie (o : Out4 H z a b c d) (p q) :
    tied4 (change7 H z a p q) (change7 H z b p q)
      (change7 H z c p q) (change7 H z d p q) := by
  have h1 := o.more p q
  have h2 := o.swap.more p q
  have h3 := o.flip.more p q
  have h4 := o.flip.swap.more p q
  have h5 := o.more q p
  have h6 := o.swap.more q p
  have h7 := o.flip.more q p
  have h8 := o.flip.swap.more q p
  simp only [change_rev H z _ p q, neg_le_neg_iff,neg_pos] at h5 h6 h7 h8
  unfold tied4
  exact ⟨h1,h2,fun h => by have := h3 h; grind only,fun h => by have := h4 h; grind only,
    h5,h6,fun h => by have := h7 h; grind only,fun h => by have := h8 h; grind only⟩



private def maxPair (H : Matrix (ZMod 7) (ZMod 7) ℂ) (z a b c d p q : ZMod 7) : Prop :=
  0 < change7 H z a p q ∧ change7 H z a p q = change7 H z b p q ∧
    change7 H z c p q < change7 H z a p q ∧ change7 H z d p q < change7 H z a p q

private lemma Out4.pair (o : Out4 H z a b c d) (t : LeadTable H T)
    (hm : maxPair H z a b c d p q) : T a q / T a p + T b q / T b p = 0 := by
  rw [← sum_pair o.ab (f := fun i => T i q / T i p)]
  refine t.peak z p q _ _ hm.1 (by simp) ?_ ?_
  · intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl
    · rfl
    · exact hm.2.1.symm
  intro i hi
  simp only [mem_insert,mem_singleton,not_or] at hi
  rcases o.cov i with e | e | rfl | rfl | e
  · exact (hi.1 e).elim
  · exact (hi.2 e).elim
  · exact hm.2.2.1
  · exact hm.2.2.2
  rw [show change7 H z i p q = 0 by simp [change7,gap,e]]
  exact hm.1

private lemma Out4.triple (o : Out4 H z a b c d) (t : LeadTable H T)
    (ha : 0 < change7 H z a p q) (hb : change7 H z b p q = change7 H z a p q)
    (hc : change7 H z c p q = change7 H z a p q) (hd : change7 H z d p q < change7 H z a p q) :
    T a q / T a p + (T b q / T b p + T c q / T c p) = 0 := by
  rw [← sum_pair o.bc (f := fun i => T i q / T i p), ← sum_insert (s := {b,c}) (a := a) (f := fun i => T i q / T i p) (by simp [o.ab,o.ac])]
  refine t.peak z p q _ _ ha (by simp) ?_ ?_
  · intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · rfl
    · exact hb
    · exact hc
  intro i hi
  simp only [mem_insert,mem_singleton,not_or] at hi
  rcases o.cov i with e | e | e | rfl | e
  · exact (hi.1 e).elim
  · exact (hi.2.1 e).elim
  · exact (hi.2.2 e).elim
  · exact hd
  rw [show change7 H z i p q = 0 by simp [change7,gap,e]]
  exact ha

private lemma Out4.triangle (o : Out4 H z a b c d) (t : LeadTable H T)
    (h₁ : maxPair H z a b c d p q) (h₂ : maxPair H z a b c d q r)
    (h₃ : maxPair H z a b c d p r) : False := by
  have e1 := o.pair t h₁
  have e2 := o.pair t h₂
  have e3 := o.pair t h₃
  have hn := t.nz
  field_simp [hn] at e1 e2 e3
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero ne_two_k7 (hn a r)) (hn b p)) (hn a q)
  linear_combination T a r * e1 - T a p * e2 + T a q * e3

set_option maxHeartbeats 800000 in
private lemma split_shape {x y u v l m : ℝ} (hl : 0 < l) (hm : 0 < m)
    (h : tied4 x y u v) (h' : tied4 (x-l) (y-l) (u+m) (v+m)) (hx : y < x) :
    u = v ∧ ((x ≤ u ∧ l ≤ y) ∨ (u + l + m ≤ y ∧ x ≤ 0)) := by
  unfold tied4 at *
  grind only



private structure Fork4 (H : Matrix (ZMod 7) (ZMod 7) ℂ) (z a b c d p q : ZMod 7) : Prop where
  up : 0 < change7 H z a p q
  down : change7 H z c p q < 0
  eq1 : change7 H z b p q = change7 H z a p q
  eq2 : change7 H z d p q = change7 H z c p q

private lemma Fork4.flip (f : Fork4 H z a b c d p q) : Fork4 H z c d a b q p := by
  constructor <;> simp only [change_rev H z _ p q, f.eq1, f.eq2, neg_pos, neg_lt_zero] <;>
    first | exact f.down | exact f.up

private lemma Fork4.pair (f : Fork4 H z a b c d p q) : maxPair H z a b c d p q :=
  ⟨f.up,f.eq1.symm,f.down.trans f.up, f.eq2.trans_lt (f.down.trans f.up)⟩

private def above4 (H : Matrix (ZMod 7) (ZMod 7) ℂ) (z a b c d p q r : ZMod 7) : Prop :=
  change7 H z b r q < change7 H z a r q ∧ change7 H z a p q ≤ change7 H z b r q ∧
  change7 H z c r q = change7 H z a r q ∧ change7 H z d r q = change7 H z a r q

private def below4 (H : Matrix (ZMod 7) (ZMod 7) ℂ) (z a b c d p q r : ZMod 7) : Prop :=
  change7 H z b r q < change7 H z a r q ∧ change7 H z a r q ≤ 0 ∧
  change7 H z c r q + change7 H z a p q - change7 H z c p q = change7 H z b r q ∧
  change7 H z d r q = change7 H z c r q

private lemma Fork4.split (f : Fork4 H z a b c d p q) (o : Out4 H z a b c d)
    (t : LeadTable H T) (hr : change7 H z b r q < change7 H z a r q) :
    above4 H z a b c d p q r ∨ below4 H z a b c d p q r := by
  have ht := o.tie r p
  simp only [change_sub H z _ p q r, f.eq1, f.eq2, sub_eq_add_neg] at ht
  obtain ⟨hu,hv⟩ := split_shape f.up (neg_pos.mpr f.down) (o.tie r q)
    (by simpa only [sub_eq_add_neg] using ht) hr
  have h1 := f.up
  have h2 := f.down
  rcases hv with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · rcases hx.eq_or_lt with h | h
    · exact Or.inl ⟨hr,hy,h.symm,hu.symm.trans h.symm⟩
    exfalso
    apply o.flip.triangle t (p := r) (q := q) (r := p) _ f.flip.pair
    · unfold maxPair
      simp only [change_sub H z _ p q r, f.eq1, f.eq2]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · exact ⟨by linarith,hu,h,hr.trans h⟩
  · rcases hx.eq_or_lt with h | h
    · exact Or.inr ⟨hr,hy,by linarith,hu.symm⟩
    exfalso
    apply o.flip.triangle t f.flip.pair (r := r)
    · unfold maxPair
      simp only [change_rev H z _ r p, change_sub H z _ p q r,f.eq1,f.eq2]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · unfold maxPair
      simp only [change_rev H z _ r q]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma no_double_extreme {a b c d : ℝ} (h : tied4 a b c d)
    (ha : b < a) (hc : d < c) (hd : a < d) : False := by
  unfold tied4 at h
  grind only

private lemma Fork4.both (f : Fork4 H z a b c d p q) (o : Out4 H z a b c d)
    (hr : above4 H z a b c d p q r) (hs : above4 H z c d a b q p s) : False := by
  have hp := o.flip.swap.flip.tie r s
  simp only [change_sub H z _ s p r, change_sub H z _ p q r, f.eq1,f.eq2] at hp
  have ha := f.up
  have hc := f.down
  unfold above4 at hr hs
  exact no_double_extreme hp (by linarith) (by linarith) (by linarith)

private lemma Fork4.neither (f : Fork4 H z a b c d p q) (o : Out4 H z a b c d)
    (hr : below4 H z a b c d p q r) (hs : below4 H z c d a b q p s) : False := by
  have ha := f.up
  have hc := f.down
  unfold below4 at hr hs
  simp only [change_rev H z _ p q] at hs
  have ht := o.flip.swap.tie r s
  simp only [change_sub H z _ s p r, change_sub H z _ p q r, f.eq1,f.eq2] at ht
  exact no_double_extreme ht (by linarith) (by linarith) (by linarith)



private lemma same_ratio {a b c d e f : k7}
    (ha : a ≠ 0) (_hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) (hf : f ≠ 0)
    (h : a / c + b / d = 0) (k : a / e + b / f = 0) : c / e = d / f := by
  field_simp at h k ⊢
  apply mul_left_cancel₀ ha
  linear_combination c * k - e * h

private lemma inv_pair {a b c d : k7} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hd : d ≠ 0) (h : a / c + b / d = 0) : c / a + d / b = 0 := by
  field_simp at h ⊢
  linear_combination h

private lemma seven_constraints (hn : ∀ i j, T i j ≠ 0)
    (h1 : T a q / T a p + T b q / T b p = 0)
    (h2 : T c p / T c q + T d p / T d q = 0)
    (h3 : T c p / T c r + T d p / T d r = 0)
    (h4 : T a s / T a p + T b s / T b p = 0)
    (h5 : T c q / T c r + (T d q / T d r + T a q / T a r) = 0)
    (h6 : T a s / T a q + (T b s / T b q + T d s / T d q) = 0)
    (h7 : T a s / T a r + T d s / T d r = 0) : False := by
  have hc := same_ratio (hn _ _) (hn _ _) (hn _ _) (hn _ _) (hn _ _) (hn _ _) h2 h3
  have hb := same_ratio (hn _ _) (hn _ _) (hn _ _) (hn _ _) (hn _ _) (hn _ _)
    (inv_pair (hn _ _) (hn _ _) (hn _ _) (hn _ _) h4)
    (inv_pair (hn _ _) (hn _ _) (hn _ _) (hn _ _) h1)
  rw [hc] at h5
  rw [← hb] at h6
  have e (i) : T i s / T i r = T i s / T i q * (T i q / T i r) := by field_simp [hn]
  rw [e a, e d] at h7
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero ne_two_k7 ne_two_k7)
    (div_ne_zero (hn a s) (hn a q))) (div_ne_zero (hn d q) (hn d r))
  linear_combination (T a s / T a q) * h5 + (T d q / T d r) * h6 - h7

private lemma Fork4.mixed (f : Fork4 H z a b c d p q) (o : Out4 H z a b c d)
    (t : LeadTable H T) (hr : above4 H z a b c d p q r) (hs : below4 H z c d a b q p s) :
    False := by
  have ha := f.up
  have hc := f.down
  unfold above4 at hr
  unfold below4 at hs
  simp only [change_rev H z _ p q] at hs
  refine seven_constraints (r := r) (s := s) t.nz (o.pair t f.pair) (o.flip.pair t f.flip.pair)
    (o.flip.pair t ?_) (o.pair t ?_) (o.flip.triple t ?_ ?_ ?_ ?_)
    (o.flip.swap.flip.triple t ?_ ?_ ?_ ?_) ?_
  · unfold maxPair
    simp only [change_sub H z _ p q r, f.eq1, f.eq2]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · unfold maxPair
    simp only [change_rev H z _ s p]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · rw [change_rev H z a s q,change_sub H z a q p s,change_rev H z a p q]
    linarith
  · simp only [change_rev H z _ s q,change_sub H z _ q p s,change_rev H z _ p q,f.eq1]
    linarith
  · simp only [change_rev H z _ s q,change_sub H z _ q p s,change_rev H z _ p q,f.eq2]
    linarith
  · simp only [change_rev H z _ s q,change_sub H z _ q p s,change_rev H z _ p q]
    linarith
  have o' : Out4 H z a d b c :=
    ⟨o.mat,fun i => by have := o.cov i; grind only,o.ad,o.ab,o.ac,o.bd.symm,o.cd.symm,o.bc⟩
  apply o'.pair t
  unfold maxPair
  simp only [change_sub H z _ s p r, change_sub H z _ p q r, f.eq1,f.eq2]
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩



private lemma Fork4.contra (f : Fork4 H z a b c d p q) (o : Out4 H z a b c d)
    (t : LeadTable H T) (hr : change7 H z b r q < change7 H z a r q)
    (hs : change7 H z d s p < change7 H z c s p) : False := by
  rcases f.split o t hr with h | h <;> rcases f.flip.split o.flip t hs with h' | h'
  · exact f.both o h h'
  · exact f.mixed o t h h'
  · exact f.flip.mixed o.flip t h' h
  · exact f.neither o h h'

private lemma Fork4.no_right (f : Fork4 H z a b c d p q) (o : Out4 H z a b c d)
    (t : LeadTable H T) (hr : change7 H z b r q < change7 H z a r q)
    (hne : wt H c ≠ wt H d) : False := by
  obtain ⟨s,hs⟩ := diff_nonconstant o.mat hne (gap H d c p)
  have h : change7 H z d s p ≠ change7 H z c s p := by
    unfold change7 gap
    unfold gap at hs
    exact fun e => hs (by linarith)
  rcases lt_or_gt_of_ne h with h | h
  · exact f.contra o t hr h
  have f' : Fork4 H z a b d c p q :=
    ⟨f.up,f.eq2.trans_lt f.down,f.eq1,f.eq2.symm⟩
  exact f'.contra o.flip.swap.flip t hr h

private lemma Fork4.impossible (f : Fork4 H z a b c d p q) (o : Out4 H z a b c d)
    (t : LeadTable H T) (hab : wt H a ≠ wt H b) (hcd : wt H c ≠ wt H d) : False := by
  obtain ⟨r,hr⟩ := diff_nonconstant o.mat hab (gap H b a q)
  have h : change7 H z b r q ≠ change7 H z a r q := by
    unfold change7 gap
    unfold gap at hr
    exact fun e => hr (by linarith)
  rcases lt_or_gt_of_ne h with h | h
  · exact f.no_right o t h hcd
  have f' : Fork4 H z b a c d p q :=
    ⟨f.up.trans_eq f.eq1.symm,f.down,f.eq1.symm,f.eq2⟩
  exact f'.no_right o.swap t h hcd

private def outside_unique (H : Matrix (ZMod 7) (ZMod 7) ℂ) (z : ZMod 7) : Prop :=
  ∀ i j, i ∉ layer H z → j ∉ layer H z → i ≠ j → wt H i ≠ wt H j

private lemma outside_move (h : CHad H) (hz : (layer H z).card = 3)
    (ha : 0 < change7 H z a p q) (hc : change7 H z c p q < 0) :
    ∃ b d, Out4 H z a b c d ∧ Fork4 H z a b c d p q ∧
      a ∉ layer H z ∧ b ∉ layer H z ∧ c ∉ layer H z ∧ d ∉ layer H z := by
  obtain ⟨b,hb,hle⟩ := wt_extreme h z a p q
  obtain ⟨d,hd,hge⟩ := wt_extreme h z c q p
  change change7 H z a p q ≤ change7 H z b p q at hle
  change change7 H z c q p ≤ change7 H z d q p at hge
  rw [change_rev H z c p q, change_rev H z d p q,neg_le_neg_iff] at hge
  have h0 (i) (hi : i ∈ layer H z) : change7 H z i p q = 0 := by
    simp [change7,gap,(mem_layer _ _).mp hi]
  have a' : a ∉ layer H z := fun hin => ha.ne' (h0 _ hin)
  have b' : b ∉ layer H z := fun hin => (ha.trans_le hle).ne' (h0 _ hin)
  have c' : c ∉ layer H z := fun hin => hc.ne (h0 _ hin)
  have d' : d ∉ layer H z := fun hin => (hge.trans_lt hc).ne (h0 _ hin)
  have ac : a ≠ c := by rintro rfl; linarith
  have ad : a ≠ d := by rintro rfl; linarith
  have bc : b ≠ c := by rintro rfl; linarith
  have bd : b ≠ d := by rintro rfl; linarith
  have he : ({a,b,c,d} : Finset (ZMod 7)) = (layer H z)ᶜ := by
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff, a',b',c',d']
    · rw [card_compl, ZMod.card,hz,card_eq_four.mpr ⟨a,b,c,d,hb.symm,ac,ad,bc,bd,hd.symm,rfl⟩]
  have o : Out4 H z a b c d := by
    refine ⟨h,?_,hb.symm,ac,ad,bc,bd,hd.symm⟩
    intro i
    by_cases hi : i ∈ layer H z
    · exact .inr (.inr (.inr (.inr ((mem_layer _ _).mp hi))))
    have hi' := mem_compl.mpr hi
    simp only [← he,mem_insert,mem_singleton] at hi'
    grind only
  have ht := o.tie p q
  unfold tied4 at ht
  exact ⟨b,d,o,⟨ha,hc,by grind only,by grind only⟩,a',b',c',d'⟩

private def isChain7 (H : Matrix (ZMod 7) (ZMod 7) ℂ) (z : ZMod 7) : Prop :=
  ∀ p q a c, 0 < change7 H z a p q → 0 ≤ change7 H z c p q

private lemma triple_chain (h : CHad H) (hz : (layer H z).card = 3)
    (hu : outside_unique H z) : isChain7 H z := by
  obtain ⟨T,t⟩ := lead_table_exists h
  intro p q a c ha
  by_contra! hc
  obtain ⟨b,d,o,f,ha',hb,hc',hd⟩ := outside_move h hz ha hc
  exact f.impossible o t (hu a b ha' hb o.ab) (hu c d hc' hd o.cd)



private lemma chain_lower (ch : isChain7 H z) {p r : ZMod 7}
    (he : ∑ i, gap H i z p ≤ ∑ i, gap H i z r) (i) : 0 ≤ change7 H z i r p := by
  by_contra! hx
  have hi : 0 < change7 H z i p r := by rw [change_rev H z i r p]; linarith
  apply he.not_gt
  exact sum_lt_sum (fun j _ => sub_nonneg.mp (ch _ _ _ j hi))
    ⟨i,mem_univ _,sub_pos.mp hi⟩

private lemma chain_bottom (h : CHad H) (hP : ∃ i j, ‖ι (Hᵀ i j)‖ ≠ 1)
    (ch : isChain7 H z) :
    ∃ p q a, (∀ r i, 0 ≤ change7 H z i r p) ∧
    (∀ r ∉ layer Hᵀ p, ∀ i, 0 ≤ change7 H z i r q) ∧ 0 < change7 H z a q p := by
  let f (t) := ∑ i, gap H i z t
  obtain ⟨p,_,hp⟩ := exists_min_image univ f univ_nonempty
  obtain ⟨k,hk⟩ := layer_proper h.transpose hP p
  obtain ⟨q,hq,hq'⟩ := exists_min_image (layer Hᵀ p)ᶜ f ⟨k,mem_compl.mpr hk⟩
  have h₁ (r i) : 0 ≤ change7 H z i r p := chain_lower ch (hp r (mem_univ _)) i
  have h₂ (r) (hr : r ∉ layer Hᵀ p) (i) : 0 ≤ change7 H z i r q :=
    chain_lower ch (hq' r (mem_compl.mpr hr)) i
  by_contra! hn
  have hall (i) : change7 H z i q p = 0 := le_antisymm (hn p q i h₁ h₂) (h₁ q i)
  apply mem_compl.mp hq
  apply (mem_layer _ _).mpr
  ext i
  have h0 := hall 0
  have hi := hall i
  simp only [change7,gap,wt_transpose] at h0 hi ⊢
  have eq : wt H 0 q = wt H 0 p := by simp [wt,h.row0]
  linarith

private lemma chain_floor (hp : ∀ r i, 0 ≤ change7 H z i r p)
    (hq : ∀ r ∉ layer Hᵀ p, ∀ i, 0 ≤ change7 H z i r q)
    (ha : 0 < change7 H z a q p) : floorSet H a z = layer Hᵀ p := by
  ext i
  rw [floor_mem]
  constructor
  · intro h
    by_contra hn
    have h₁ := h p
    have h₂ := hq i hn a
    unfold change7 at ha h₂
    linarith
  · intro hi j
    have he (s) : wt H s i = wt H s p := congrFun ((mem_layer _ _).mp hi) s
    simpa only [gap,he] using (show gap H a z p ≤ gap H a z j from sub_nonneg.mp (hp j a))

private lemma chain_two (h : CHad H) (ch : isChain7 H z) (hP : ∃ i j, ‖ι (Hᵀ i j)‖ ≠ 1) (hm : 3 < countLayers Hᵀ)
    (hp : ∀ r i, 0 ≤ change7 H z i r p)
    (hq : ∀ r ∉ layer Hᵀ p, ∀ i, 0 ≤ change7 H z i r q)
    (ha : 0 < change7 H z a q p) : ∃ u, u ≠ p ∧ layer Hᵀ p = {u,p} := by
  have e := chain_floor hp hq ha
  have hc := layer_card_le h.transpose hP p
  have hl := floor_bound h a z
  rw [e] at hl
  have cc : (layer Hᵀ p).card = 2 := by
    by_contra hne
    have hu := triple_outside h.transpose hP hm (show (layer Hᵀ p).card = 3 by omega)
    let f (t) := ∑ i, gap H i z t
    obtain ⟨u,-,h₁⟩ := exists_max_image univ f univ_nonempty
    have hem : u ∉ layer Hᵀ p := by
      intro hu
      have he (i) : wt H i u = wt H i p := congrFun ((mem_layer _ _).mp hu) i
      have h' := chain_lower ch (h₁ q (mem_univ _)) a
      simp only [change7,gap,he] at h' ha
      linarith
    have hs (i) (hi : i ∈ layer Hᵀ u) : i = u := by
      have eq := (mem_layer _ _).mp hi
      by_contra hn
      exact hu i u (fun he => hem ((mem_layer _ _).mpr (eq.symm.trans ((mem_layer _ _).mp he))))
        hem hn eq
    obtain ⟨v,hv,h₂⟩ := exists_max_image (univ.erase u) f
      ⟨p,mem_erase.mpr ⟨fun e' => hem ((mem_layer _ _).mpr (congrArg _ e'.symm)),mem_univ _⟩⟩
    have hex : ∃ i, 0 < change7 H z i u v := by
      by_contra! hno
      have h0 (i) : change7 H z i u v = 0 :=
        le_antisymm (hno i) (chain_lower ch (h₁ v (mem_univ _)) i)
      apply (mem_erase.mp hv).1
      apply hs
      apply (mem_layer _ _).mpr
      ext i
      have h₃ := h0 i
      have h₄ := h0 0
      simp only [wt_transpose,change7,gap] at h₃ h₄ ⊢
      have he : wt H 0 u = wt H 0 v := by simp [wt,h.row0]
      linarith
    obtain ⟨i,hi⟩ := hex
    have sub : floorSet H z i ⊆ {u} := by
      intro k hk
      rw [mem_singleton]
      by_contra hne
      have h₃ := chain_lower ch (h₂ k (mem_erase.mpr ⟨hne, mem_univ _⟩)) i
      have h₄ := floor_mem.mp hk u
      unfold change7 gap at hi h₃
      unfold gap at h₄
      linarith
    have := (floor_bound h z i).trans (card_le_card sub)
    simp at this
  obtain ⟨u,hu,hu'⟩ := exists_mem_ne (show 1 < (layer Hᵀ p).card by omega) p
  refine ⟨u,hu',Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
  · exact insert_subset hu (singleton_subset_iff.mpr ((mem_layer _ _).mpr rfl))
  rw [cc,card_eq_two.mpr ⟨u,p,hu',rfl⟩]



private lemma out4_more (h : CHad H) (hz : (layer H z).card = 3)
    (ha : 0 < change7 H z a q p) :
    ∃ b c d, Out4 H z a b c d ∧ 0 < change7 H z b q p ∧
      a ∉ layer H z ∧ b ∉ layer H z ∧ c ∉ layer H z ∧ d ∉ layer H z := by
  obtain ⟨b,hb,hle⟩ := wt_extreme h z a q p
  change change7 H z a q p ≤ change7 H z b q p at hle
  have h0 (i) (hi : i ∈ layer H z) : change7 H z i q p = 0 := by
    simp [change7,gap,(mem_layer _ _).mp hi]
  have a' : a ∉ layer H z := fun hin => ha.ne' (h0 _ hin)
  have b' : b ∉ layer H z := fun hin => (ha.trans_le hle).ne' (h0 _ hin)
  have he : ((layer H z ∪ {a,b})ᶜ).card = 2 := by
    rw [card_compl, ZMod.card, card_union_of_disjoint (by
      rw [disjoint_right]; simp [a',b']), hz, card_eq_two.mpr ⟨a,b,hb.symm,rfl⟩]
  obtain ⟨c,d,hcd,e⟩ := card_eq_two.mp he
  have hc : c ∈ (layer H z ∪ {a,b})ᶜ := by rw [e]; simp
  have hd : d ∈ (layer H z ∪ {a,b})ᶜ := by rw [e]; simp
  simp only [mem_compl,mem_union,mem_insert,mem_singleton,not_or] at hc hd
  refine ⟨b,c,d,⟨h,?_,hb.symm,Ne.symm hc.2.1,Ne.symm hd.2.1,Ne.symm hc.2.2,Ne.symm hd.2.2,hcd⟩,
    ha.trans_le hle,a',b',hc.1,hd.1⟩
  intro i
  by_cases hi : i ∈ layer H z ∪ {a,b}
  · simp only [mem_union,mem_insert,mem_singleton,mem_layer] at hi
    grind only
  have hi' := mem_compl.mpr hi
  rw [e,mem_insert,mem_singleton] at hi'
  grind only

private lemma out4_sums (o : Out4 H z a b c d) (hz : (layer H z).card = 3)
    (ha : a ∉ layer H z) (hb : b ∉ layer H z) (hc : c ∉ layer H z) (hd : d ∉ layer H z)
    (v : ZMod 7 → k7) (hs : ∑ i, v i = 0)
    (ht : ∀ i ∈ layer H z, v i = v z)
    (h1 : v a = - v z) (h2 : v b = - v z) : v c + v d + v z = 0 := by
  have e : (layer H z)ᶜ = {a,b,c,d} := by
    ext i
    simp only [mem_compl,mem_insert,mem_singleton]
    have hi := o.cov i
    rw [← mem_layer] at hi
    grind only
  have h₁ := (sum_add_sum_compl (layer H z) v).trans hs
  rw [sum_eq_card_nsmul ht, hz,nsmul_eq_mul,e,sum_insert (by simp [o.ab,o.ac,o.ad]),
    sum_insert (by simp [o.bc,o.bd]),sum_pair o.cd,h1,h2] at h₁
  norm_num at h₁
  linear_combination h₁

variable {u : ZMod 7}

private lemma end_ratio (h : CHad H) (t : LeadTable H T)
    (hp : ∀ r i, 0 ≤ change7 H z i r p)
    (hq : ∀ r ∉ layer Hᵀ p, ∀ i, 0 ≤ change7 H z i r q)
    (hu : u ≠ p) (he : layer Hᵀ p = {u,p}) (ha : 0 < change7 H z a q p)
    (i) (hi : i ∈ layer H z) :
    T a u / T a p = -(T i u / T i p) := by
  have heq := (mem_layer _ _).mp hi
  have hup := (mem_layer _ _).mp (show u ∈ layer Hᵀ p by rw [he]; simp)
  have hn : wt H i ≠ wt H a := by
    intro hh
    simp [change7,gap,← hh,heq] at ha
  have hfloor : floorSet H a i = {u,p} := by
    rw [← he, ← chain_floor hp hq ha]
    unfold floorSet gap
    rw [heq]
  have h₁ := floor_cross h hn hfloor hu
  have hd : coord H i a u p = ratio7 Hᵀ p u a / ratio7 Hᵀ p u i := by
    simp only [coord,ratio7,transpose_apply,div_eq_mul_inv,_root_.mul_inv_rev,inv_inv]
    ring
  have hm (j) := ratio_unit h.transpose ((mem_layer _ _).mpr hup) j
  rw [hd,red_div7 (hm a) (hm i),← t.unit u p hup,← t.unit u p hup] at h₁
  simpa using (div_eq_iff (div_ne_zero (t.nz i u) (t.nz i p))).mp h₁

private structure EdgeCodes (H : Matrix (ZMod 7) (ZMod 7) ℂ) (z a b c d p q u : ZMod 7)
    (T : ZMod 7 → ZMod 7 → k7) : Prop where
  out : Out4 H z a b c d
  tab : LeadTable H T
  same : wt Hᵀ u = wt Hᵀ p
  dup : T a u / T a p = T b u / T b p
  ac : T a u / T a p ≠ T c u / T c p
  ad : T a u / T a p ≠ T d u / T d p
  cd : T c u / T c p ≠ T d u / T d p
  low : ∀ r i, 0 ≤ change7 H z i r p
  step : 0 < change7 H z a q p
  eq1 : change7 H z b q p = change7 H z a q p
  eq2 : change7 H z c q p = 0
  eq3 : change7 H z d q p = 0

private lemma edge_codes (o : Out4 H z a b c d) (t : LeadTable H T)
    (hz : (layer H z).card = 3)
    (oa : a ∉ layer H z) (ob : b ∉ layer H z) (oc : c ∉ layer H z) (od : d ∉ layer H z)
    (hp : ∀ r i, 0 ≤ change7 H z i r p)
    (hq : ∀ r ∉ layer Hᵀ p, ∀ i, 0 ≤ change7 H z i r q)
    (hu : u ≠ p) (he : layer Hᵀ p = {u,p})
    (ha : 0 < change7 H z a q p) (hb : 0 < change7 H z b q p) :
    EdgeCodes H z a b c d p q u T := by
  have hi : u ∈ layer Hᵀ p := by rw [he]; simp
  have hup := (mem_layer _ _).mp hi
  let v := fun i => T i u / T i p
  have vn (i) : v i ≠ 0 := div_ne_zero (t.nz _ _) (t.nz _ _)
  have h₁ : ∑ i, v i = 0 := by
    simp only [v,t.unit u p hup]
    exact row_red_sum o.mat.transpose hi hu
  have h₂ : ∑ i, (v i)⁻¹ = 0 := by
    simp only [v,inv_div,t.unit p u hup.symm]
    exact row_red_sum o.mat.transpose ((mem_layer _ _).mpr hup.symm) hu.symm
  have hs (i) (hi : i ∈ layer H z) : v a = -v i := end_ratio o.mat t hp hq hu he ha i hi
  have hs' : v b = -v z := end_ratio o.mat t hp hq hu he hb z ((mem_layer _ _).mpr rfl)
  have hv := hs z ((mem_layer _ _).mpr rfl)
  have ht (i) (hi : i ∈ layer H z) : v i = v z := neg_injective ((hs i hi).symm.trans hv)
  have es := out4_sums o hz oa ob oc od v h₁ ht hv hs'
  have ei := out4_sums o hz oa ob oc od (fun i => (v i)⁻¹) h₂
    (fun i hi => by rw [ht i hi]) (by simp [hv]) (by simp [hs'])
  have cd := three_distinct_squares (vn c) (vn d) (vn z) es ei
  have cz := three_distinct_squares (vn c) (vn z) (vn d)
    (by linear_combination es) (by linear_combination ei)
  have dz := three_distinct_squares (vn d) (vn z) (vn c)
    (by linear_combination es) (by linear_combination ei)
  have ac : v a ≠ v c := fun e => cz (by rw [← e,hv,neg_sq])
  have ad : v a ≠ v d := fun e => dz (by rw [← e,hv,neg_sq])
  have hc : change7 H z c q p = 0 := le_antisymm (not_lt.mp fun hx => ac
    (hv.trans (end_ratio o.mat t hp hq hu he hx z ((mem_layer _ _).mpr rfl)).symm)) (hp q c)
  have hd : change7 H z d q p = 0 := le_antisymm (not_lt.mp fun hx => ad
    (hv.trans (end_ratio o.mat t hp hq hu he hx z ((mem_layer _ _).mpr rfl)).symm)) (hp q d)
  have hi' := o.more q p ha
  have hj' := o.swap.more q p hb
  exact ⟨o,t,hup,hv.trans hs'.symm,ac,ad,fun e => cd (by rw [show v c = v d from e]),
    hp,ha,by grind only,hc,hd⟩



private lemma same_change (h : wt Hᵀ u = wt Hᵀ p) (z i r) :
    change7 H z i r u = change7 H z i r p := by
  have he (j) : wt H j u = wt H j p := congrFun h j
  simp [change7,gap,he]

private lemma no_pair_code (o : Out4 H z a b c d) (t : LeadTable H T)
    (h : wt Hᵀ u = wt Hᵀ p) (hne : T a u / T a p ≠ T b u / T b p) (r) :
    ¬ maxPair H z a b c d r p := by
  intro he
  have e := o.pair t he
  have f := o.pair t (p := r) (q := u) (by simpa only [maxPair,same_change h] using he)
  have h₁ := inv_pair (t.nz _ _) (t.nz _ _) (t.nz _ _) (t.nz _ _) f
  have h₂ := inv_pair (t.nz _ _) (t.nz _ _) (t.nz _ _) (t.nz _ _) e
  exact hne (same_ratio (t.nz _ _) (t.nz _ _) (t.nz _ _) (t.nz _ _) (t.nz _ _) (t.nz _ _) h₁ h₂)

private lemma no_three_code (o : Out4 H z a b c d) (t : LeadTable H T)
    (h : wt Hᵀ u = wt Hᵀ p) (he : T a u / T a p = T b u / T b p)
    (hne : T a u / T a p ≠ T c u / T c p) (r)
    (ha : 0 < change7 H z a r p) (hb : change7 H z b r p = change7 H z a r p)
    (hc : change7 H z c r p = change7 H z a r p)
    (hd : change7 H z d r p < change7 H z a r p) : False := by
  have e := o.triple t ha hb hc hd
  have f := o.triple t (p := r) (q := u) (by rwa [same_change h])
    (by rwa [same_change h,same_change h]) (by rwa [same_change h,same_change h])
    (by rwa [same_change h,same_change h])
  have hh (i) : T i u / T i r = T i u / T i p * (T i p / T i r) := by field_simp [t.nz]
  rw [hh a,hh b,hh c,← he] at f
  apply mul_ne_zero (sub_ne_zero.mpr hne) (div_ne_zero (t.nz c p) (t.nz c r))
  linear_combination (T a u / T a p)*e - f

private lemma EdgeCodes.swap (e : EdgeCodes H z a b c d p q u T) :
    EdgeCodes H z b a c d p q u T :=
  ⟨e.out.swap,e.tab,e.same,e.dup.symm,e.dup.symm ▸ e.ac,e.dup.symm ▸ e.ad,e.cd,
    e.low,e.step.trans_eq e.eq1.symm,e.eq1.symm,e.eq2,e.eq3⟩

private lemma EdgeCodes.turn (e : EdgeCodes H z a b c d p q u T) :
    EdgeCodes H z a b d c p q u T :=
  ⟨e.out.flip.swap.flip,e.tab,e.same,e.dup,e.ad,e.ac,e.cd.symm,
    e.low,e.step,e.eq1,e.eq3,e.eq2⟩

private lemma EdgeCodes.nac (e : EdgeCodes H z a b c d p q u T) (r) :
    ¬ maxPair H z a c b d r p := by
  have o := e.out
  have o' : Out4 H z a c b d :=
    ⟨o.mat,fun i => by have := o.cov i; grind only,o.ac,o.ab,o.ad,o.bc.symm,o.cd,o.bd⟩
  exact no_pair_code o' e.tab e.same e.ac r

private lemma EdgeCodes.split_first (e : EdgeCodes H z a b c d p q u T) (r)
    (h : change7 H z b r p < change7 H z a r p) :
    change7 H z c r p = change7 H z a r p ∧ change7 H z d r p = change7 H z a r p := by
  have h1 := e.out.tie r p
  have h2 := no_pair_code e.out.flip e.tab e.same e.cd r
  have h3 := e.nac r
  have h4 := e.turn.nac r
  have h5 := e.low r b
  unfold tied4 at h1
  unfold maxPair at h2 h3 h4
  grind only

private lemma EdgeCodes.split_last (e : EdgeCodes H z a b c d p q u T) (r)
    (h : change7 H z d r p < change7 H z c r p) :
    change7 H z b r p = change7 H z a r p ∧
      change7 H z a r p = change7 H z c r p + change7 H z a q p := by
  have h1 := e.out.tie r p
  have h2 := e.nac r
  have h3 := e.swap.nac r
  have h4 := no_three_code e.out e.tab e.same e.dup e.ac r
  have h5 := e.low r d
  unfold tied4 at h1
  unfold maxPair at h2 h3
  have hx : change7 H z b r p = change7 H z a r p ∧ change7 H z c r p < change7 H z a r p :=
    by grind only
  refine ⟨hx.1,?_⟩
  have pos := e.step
  have h₆ := e.out.flip.more r q
  simp only [change_sub H z _ q p r,e.eq1,e.eq2,e.eq3] at h₆
  apply le_antisymm _ (by grind only)
  by_contra! hgt
  apply e.out.triangle e.tab (p := r) (q := q) (r := p)
  · unfold maxPair
    simp only [change_sub H z _ q p r,e.eq1,e.eq2,e.eq3]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · exact ⟨e.step,e.eq1.symm,e.eq2.trans_lt e.step,e.eq3.trans_lt e.step⟩
  · exact ⟨by linarith,hx.1.symm,hx.2,h.trans hx.2⟩

private lemma EdgeCodes.both (e : EdgeCodes H z a b c d p q u T) (r s)
    (hr : change7 H z b r p < change7 H z a r p)
    (hs : change7 H z d s p < change7 H z c s p) : False := by
  have h := e.out.flip.swap.flip.tie r s
  simp only [change_sub H z _ s p r] at h
  have ha := e.step
  have h₁ := e.split_first r hr
  have h₂ := e.split_last s hs
  exact no_double_extreme h (by linarith) (by linarith) (by linarith)



private lemma no_triple (h : CHad H) (hP : ∃ i j, ‖ι (H i j)‖ ≠ 1)
    (hT : ∃ i j, ‖ι (Hᵀ i j)‖ ≠ 1) (hr : 3 < countLayers H)
    (hc : 3 < countLayers Hᵀ) (z : ZMod 7) : (layer H z).card ≤ 2 := by
  have hu := layer_card_le h hP z
  by_contra! hgt
  have hz : (layer H z).card = 3 := by omega
  have unq := triple_outside h hP hr hz
  have ch := triple_chain h hz unq
  obtain ⟨p,q,a,hp,hq,ha⟩ := chain_bottom h hT ch
  obtain ⟨u,hu,he⟩ := chain_two h ch hT hc hp hq ha
  obtain ⟨b,c,d,o,hb,oa,ob,oc,od⟩ := out4_more h hz ha
  obtain ⟨T,t⟩ := lead_table_exists h
  have e := edge_codes o t hz oa ob oc od hp hq hu he ha hb
  obtain ⟨r,hr'⟩ := diff_nonconstant h (unq a b oa ob o.ab) (gap H b a p)
  obtain ⟨s,hs'⟩ := diff_nonconstant h (unq c d oc od o.cd) (gap H d c p)
  have hr : change7 H z b r p ≠ change7 H z a r p := by
    unfold change7 gap
    unfold gap at hr'
    exact fun h => hr' (by linarith)
  have hs : change7 H z d s p ≠ change7 H z c s p := by
    unfold change7 gap
    unfold gap at hs'
    exact fun h => hs' (by linarith)
  rcases lt_or_gt_of_ne hr with hr | hr <;> rcases lt_or_gt_of_ne hs with hs | hs
  · exact e.both r s hr hs
  · exact e.turn.both r s hr hs
  · exact e.swap.both r s hr hs
  · exact e.swap.turn.both r s hr hs


end ValuationClasses

section DoubleLayers

open Finset

variable {H : Matrix (ZMod 7) (ZMod 7) ℂ} {a A b B c d i j k p q r u v : ZMod 7}

private noncomputable def invertEntries (H : Matrix (ZMod 7) (ZMod 7) ℂ) :
    Matrix (ZMod 7) (ZMod 7) ℂ := Matrix.of fun i j => (H i j)⁻¹

private lemma chad_invert (h : CHad H) : CHad (invertEntries H) := by
  refine ⟨fun i j => by simp [invertEntries,h.norm_one],fun j => by simp [invertEntries,h.row0],
    fun i => by simp [invertEntries,h.col0],?_,?_⟩
  · intro i j
    simpa only [invertEntries, Matrix.of_apply, div_eq_mul_inv, inv_inv, mul_comm, eq_comm]
      using h.row_orth j i
  · intro i j
    simpa only [invertEntries, Matrix.of_apply, div_eq_mul_inv, inv_inv, mul_comm, eq_comm]
      using h.col_orth j i



private lemma wt_neg (i j) : wt (invertEntries H) i j = -wt H i j := by
  simp [wt,invertEntries,val_inv]

private lemma layer_neg (i) : layer (invertEntries H) i = layer H i := by
  ext j
  simp only [mem_layer,funext_iff,wt_neg,neg_inj]

private lemma floor_neg (i j) : floorSet (invertEntries H) i j = floorSet H j i := by
  ext t
  simp only [floor_mem,gap,wt_neg,neg_sub_neg]

private noncomputable def lc7 (H : Matrix (ZMod 7) (ZMod 7) ℂ) (i j) :=
  all_leads.choose (ι (H i j))

private noncomputable def code7 (H : Matrix (ZMod 7) (ZMod 7) ℂ) (i j k) :=
  lc7 H j k / lc7 H i k

private lemma lnz7 (h : CHad H) (i j) : lc7 H i j ≠ 0 :=
  (map_ne_zero _).mpr (phase_ne h i j)

private lemma cnz7 (h : CHad H) (i j k) : code7 H i j k ≠ 0 :=
  div_ne_zero (lnz7 h _ _) (lnz7 h _ _)

private lemma code7_neg (i j k) : code7 (invertEntries H) i j k = (code7 H i j k)⁻¹ := by
  simp [code7,lc7,invertEntries,div_eq_mul_inv,mul_comm]

private lemma low_sum7 (h : CHad H) (i j) (hne : i ≠ j) :
    ∑ t ∈ floorSet H i j, code7 H j i t = 0 := by
  by_cases he : wt H i = wt H j
  · have hf : floorSet H i j = univ := by ext t; simp [floor_mem,gap,he]
    have e (k) : code7 H j i k = red (ratio7 H j i k) := by
      rw [← all_leads.choose_spec _ (ratio_unit h ((mem_layer _ _).mpr he) k)]
      simp [code7,lc7,ratio7]
    simp only [hf,e]
    exact row_red_sum h ((mem_layer _ _).mpr he) hne
  obtain ⟨k,hk⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (floor_bound h i j))
  have hc (t) (ht : t ∈ floorSet H i j) : gap H i j t = gap H i j k :=
    le_antisymm (floor_mem.mp ht k) (floor_mem.mp hk t)
  have hs := leading_sum h (Ne.symm he) _ k hc (fun t ht => lt_of_not_ge fun hle =>
    ht (floor_mem.mpr fun w => le_trans hle (floor_mem.mp hk w)))
  have e (t) (ht : t ∈ floorSet H i j) :
      red (coord H j i t k) = code7 H j i t / code7 H j i k := by
    rw [← all_leads.choose_spec _ (coord_unit h (hc t ht))]
    simp [code7,lc7,coord,ratio7]
  rw [sum_congr rfl e, ← sum_div] at hs
  exact (div_eq_zero_iff.mp hs).resolve_right (cnz7 h _ _ _)

private lemma codes_sum (h : CHad H) (hi : i ≠ j) (he : wt H i = wt H j) :
    (∑ t, code7 H i j t) = 0 ∧ (∑ t, (code7 H i j t)⁻¹) = 0 := by
  have f₁ : floorSet H j i = univ := by ext t; simp [floor_mem,gap,he]
  have f₂ : floorSet H i j = univ := by ext t; simp [floor_mem,gap,he]
  constructor
  · simpa only [f₁] using low_sum7 h j i hi.symm
  · simp only [code7,inv_div]
    simpa only [f₂,code7] using low_sum7 h i j hi

private lemma code7_equal (h : CHad H)
    (he : code7 H i a p + code7 H i a q = 0)
    (hf : code7 H j a p + code7 H j a q = 0) : code7 H i j p = code7 H i j q := by
  unfold code7 at *
  have hn := lnz7 h
  field_simp [hn] at he hf ⊢
  apply mul_left_cancel₀ (hn a p)
  linear_combination lc7 H j p * he - lc7 H i p * hf

private structure TwoPairs (H : Matrix (ZMod 7) (ZMod 7) ℂ) (a A b B : ZMod 7) : Prop where
  mat : CHad H
  one : layer H a = {a,A}
  two : layer H b = {b,B}
  aa : a ≠ A
  bb : b ≠ B
  diff : wt H a ≠ wt H b

private lemma TwoPairs.flip (o : TwoPairs H a A b B) : TwoPairs H b B a A :=
  ⟨o.mat,o.two,o.one,o.bb,o.aa,o.diff.symm⟩

private lemma TwoPairs.inv (o : TwoPairs H a A b B) : TwoPairs (invertEntries H) a A b B := by
  refine ⟨chad_invert o.mat,(layer_neg _).trans o.one,(layer_neg _).trans o.two,o.aa,o.bb,?_⟩
  simp only [Ne,funext_iff,wt_neg,neg_inj]
  exact fun e => o.diff (funext e)

private lemma TwoPairs.row (o : TwoPairs H a A b B) : wt H A = wt H a :=
  (mem_layer _ _).mp (by rw [o.one]; simp)

private def rest7 (a A b B : ZMod 7) : Finset (ZMod 7) := ({a,A,b,B} : Finset _)ᶜ

private lemma TwoPairs.dist (o : TwoPairs H a A b B) :
    a ≠ b ∧ a ≠ B ∧ A ≠ b ∧ A ≠ B := by
  have h := o.diff
  have h₁ := o.row
  have h₂ := o.flip.row
  grind only

private lemma TwoPairs.rest (o : TwoPairs H a A b B) : (rest7 a A b B).card = 3 := by
  obtain ⟨h1,h2,h3,h4⟩ := o.dist
  rw [rest7,card_compl,ZMod.card,card_eq_four.mpr ⟨a,A,b,B,o.aa,h1,h2,h3,h4,o.bb,rfl⟩]

private lemma rest_flip : rest7 a A b B = rest7 b B a A := by
  ext i
  simp only [rest7,mem_compl,mem_insert,mem_singleton]
  tauto



private lemma column_min (h : CHad H) (hp : p ≠ q) (a)
    (D : Finset (ZMod 7)) (_ha : a ∈ D)
    (eq : ∀ j ∈ D, change7 H a j p q = 0)
    (gt : ∀ j ∉ D, 0 < change7 H a j p q) :
    ∑ i ∈ D, lc7 H i p / lc7 H i q = 0 := by
  have ee : floorSet Hᵀ p q = D := by
    ext j
    rw [floor_mem]
    constructor
    · intro hj
      by_contra h'
      have h1 := hj a
      have h2 := gt j h'
      simp only [change7,gap,wt_transpose] at h1 h2
      linarith
    · intro hj k
      have h₁ := eq j hj
      have h₂ : 0 ≤ change7 H a k p q := by
        by_cases hk : k ∈ D
        · exact (eq k hk).ge
        · exact (gt k hk).le
      simp only [change7,gap,wt_transpose] at h₁ h₂ ⊢
      linarith
  rw [← ee]
  exact low_sum7 h.transpose p q hp

private lemma TwoPairs.isolate (o : TwoPairs H a A b B)
    (hb : 0 < change7 H a b q p) (h : ∀ i ∈ rest7 a A b B, 0 < change7 H a i q p) :
    code7 H a A q = - code7 H a A p := by
  have hqp : q ≠ p := by rintro rfl; simp [change7] at hb
  have hu := column_min o.mat hqp a {a,A} (by simp) (by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl <;> simp [change7,gap,o.row]) (by
    intro i hi
    by_cases hbi : i = b
    · exact hbi.symm ▸ hb
    by_cases hBi : i = B
    · subst i; simpa only [change7,gap,o.flip.row] using hb
    exact h i (by simp [rest7,hbi,hBi]; simpa using hi))
  rw [sum_pair o.aa] at hu
  have hn := lnz7 o.mat
  unfold code7
  field_simp [hn] at hu ⊢
  linear_combination hu

private lemma TwoPairs.equal_code (o : TwoPairs H a A b B) (hi : i ∈ rest7 a A b B)
    (hpq : p ≠ q) (he : floorSet H i a = {p,q}) :
    code7 H a A p = code7 H a A q := by
  have he' : floorSet H i A = {p,q} := by simpa [floorSet,gap,o.row] using he
  have h₁ := low_sum7 o.mat i a (by simp [rest7] at hi; exact hi.1)
  have h₂ := low_sum7 o.mat i A (by simp [rest7] at hi; exact hi.2.1)
  rw [he,sum_pair hpq] at h₁
  rw [he',sum_pair hpq] at h₂
  exact code7_equal o.mat h₁ h₂

private lemma TwoPairs.extreme (o : TwoPairs H a A b B) (i : ZMod 7)
    (ha : 0 < change7 H a i q p) (hb : change7 H a b q p < change7 H a i q p) :
    ∃ j ∈ rest7 a A b B, j ≠ i ∧ change7 H a i q p ≤ change7 H a j q p := by
  obtain ⟨j,hj,he⟩ := wt_extreme o.mat a i q p
  change change7 H a i q p ≤ change7 H a j q p at he
  refine ⟨j,?_,hj,he⟩
  apply mem_compl.mpr
  simp only [mem_insert,mem_singleton]
  rintro (rfl | rfl | rfl | rfl)
  · exact (ha.trans_le he).ne (by simp [change7,gap])
  · exact (ha.trans_le he).ne (by simp [change7,gap,o.row])
  · exact hb.not_ge he
  · exact hb.not_ge (by simpa only [change7,gap,o.flip.row] using he)

private lemma low_delta (lo : p ∈ floorSet H b a) (hi : q ∉ floorSet H b a) :
    0 < change7 H a b q p := by
  exact sub_pos.mpr (lt_of_not_ge fun e => hi (floor_mem.mpr fun i =>
    le_trans e (floor_mem.mp lo i)))

private lemma level_delta (lo : p ∈ floorSet H b a) (hi : q ∈ floorSet H b a) :
    change7 H a b q p = 0 := sub_eq_zero.mpr (le_antisymm (floor_mem.mp hi p) (floor_mem.mp lo q))

/-- On a single extremal layer only three row coordinates can still vary. -/
private lemma TwoPairs.tie (o : TwoPairs H a A b B) (hp : p ∈ floorSet H b a)
    (hq : q ∈ floorSet H b a) {x y z}
    (he : rest7 a A b B = {x,y,z}) :
    tied (change7 H a x q p) (change7 H a y q p) (change7 H a z q p) := by
  have max' (i) (h : 0 < change7 H a i q p) :
      ∃ j, (j = x ∨ j = y ∨ j = z) ∧ j ≠ i ∧ change7 H a i q p ≤ change7 H a j q p := by
    obtain ⟨j,hj,hji,h'⟩ := o.extreme i h ((level_delta hp hq).trans_lt h)
    rw [he,mem_insert,mem_insert,mem_singleton] at hj
    exact ⟨j,hj,hji,h'⟩
  have min' (i) (h : change7 H a i q p < 0) :
      ∃ j, (j = x ∨ j = y ∨ j = z) ∧ j ≠ i ∧ change7 H a j q p ≤ change7 H a i q p := by
    have h' : 0 < change7 H a i p q := by rw [change_rev H a i q p]; linarith
    obtain ⟨j,hj,hji,h''⟩ := o.extreme i h' ((level_delta hq hp).trans_lt h')
    rw [he,mem_insert,mem_insert,mem_singleton] at hj
    rw [change_rev H a i q p,change_rev H a j q p, neg_le_neg_iff] at h''
    exact ⟨j,hj,hji,h''⟩
  unfold tied
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_,fun h => ?_,fun h => ?_,fun h => ?_⟩
  · obtain ⟨j,hj,hjx,hl⟩ := max' x h; grind only
  · obtain ⟨j,hj,hjx,hl⟩ := max' y h; grind only
  · obtain ⟨j,hj,hjx,hl⟩ := max' z h; grind only
  · obtain ⟨j,hj,hjx,hl⟩ := min' x h; grind only
  · obtain ⟨j,hj,hjx,hl⟩ := min' y h; grind only
  · obtain ⟨j,hj,hjx,hl⟩ := min' z h; grind only



private def strictRest (H : Matrix (ZMod 7) (ZMod 7) ℂ) (a A b B p q : ZMod 7) :=
  ∀ i ∈ rest7 a A b B, 0 < change7 H a i q p

private def goesUp (H : Matrix (ZMod 7) (ZMod 7) ℂ) (a A b B p q : ZMod 7) :=
  (∀ i ∈ rest7 a A b B, 0 ≤ change7 H a i q p) ∧
    ∃ i ∈ rest7 a A b B, 0 < change7 H a i q p

private def separated7 (H : Matrix (ZMod 7) (ZMod 7) ℂ) (a b : ZMod 7) :=
  ∀ i ∈ floorSet H b a, ∀ j ∈ floorSet H b a, i ≠ j → wt Hᵀ i ≠ wt Hᵀ j

private lemma TwoPairs.flat (o : TwoPairs H a A b B) (hp : p ∈ floorSet H b a)
    (hq : q ∈ floorSet H b a) (he : ∀ i ∈ rest7 a A b B, change7 H a i q p = 0) :
    wt Hᵀ p = wt Hᵀ q := by
  have e (i) : change7 H a i q p = 0 := by
    by_cases hi : i ∈ rest7 a A b B
    · exact he i hi
    simp only [rest7,mem_compl,not_not,mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · simp [change7,gap]
    · simp [change7,gap,o.row]
    · exact level_delta hp hq
    · simpa only [change7,gap,o.flip.row] using level_delta hp hq
  ext i
  have h₁ := e i
  have h₂ := e 0
  simp only [change7,gap,wt_transpose] at h₁ h₂ ⊢
  have h0 : wt H 0 p = wt H 0 q := by simp [wt,o.mat.row0]
  linarith

private lemma TwoPairs.rise (o : TwoPairs H a A b B) (hp : p ∈ floorSet H b a)
    (hq : q ∈ floorSet H b a) (hne : wt Hᵀ p ≠ wt Hᵀ q)
    (hs : (∑ i ∈ rest7 a A b B, gap H i a p) ≤ ∑ i ∈ rest7 a A b B, gap H i a q) :
    goesUp H a A b B p q := by
  obtain ⟨x,y,z,hxy,hxz,hyz,e⟩ := card_eq_three.mp o.rest
  have ht := o.tie hp hq e
  have h0 : 0 ≤ ∑ i ∈ rest7 a A b B, change7 H a i q p := by
    unfold change7
    rwa [sum_sub_distrib,sub_nonneg]
  rw [e,sum_insert (by simp [hxy,hxz]),sum_pair hyz] at h0
  unfold tied at ht
  have ha (i) (hi : i ∈ rest7 a A b B) : 0 ≤ change7 H a i q p := by
    rw [e,mem_insert,mem_insert,mem_singleton] at hi
    grind only
  refine ⟨ha,?_⟩
  by_contra! h
  exact hne (o.flat hp hq fun i hi => le_antisymm (h i hi) (ha i hi))

private lemma TwoPairs.pause (o : TwoPairs H a A b B) (hp : p ∈ floorSet H b a)
    (hq : q ∈ floorSet H b a) (hr : goesUp H a A b B p q)
    (h : ¬ strictRest H a A b B p q) :
    ∃ i ∈ rest7 a A b B, change7 H a i q p = 0 ∧
    ∀ j ∈ rest7 a A b B, j ≠ i → 0 < change7 H a j q p := by
  unfold strictRest at h
  push Not at h
  obtain ⟨i,hi,h₁⟩ := h
  obtain ⟨k,hk,h₂⟩ := hr.2
  obtain ⟨l,hl,hlk,h₃⟩ := o.extreme k h₂ ((level_delta hp hq).trans_lt h₂)
  have hki : k ≠ i := by rintro rfl; linarith
  have hli : l ≠ i := by rintro rfl; linarith
  have he : ({k,l,i} : Finset _) = rest7 a A b B := by
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff,hk,hl,hi]
    · rw [o.rest,card_eq_three.mpr ⟨k,l,i,hlk.symm,hki,hli,rfl⟩]
  refine ⟨i,hi,le_antisymm h₁ (hr.1 i hi),?_⟩
  intro j hj hji
  rw [← he,mem_insert,mem_insert,mem_singleton] at hj
  grind only

private noncomputable def blockSum (H : Matrix (ZMod 7) (ZMod 7) ℂ) (a A b B p q) :=
  lc7 H a q / lc7 H a p + lc7 H A q / lc7 H A p +
  lc7 H b q / lc7 H b p + lc7 H B q / lc7 H B p

private lemma TwoPairs.block (o : TwoPairs H a A b B) (hp : p ∈ floorSet H b a)
    (hq : q ∈ floorSet H b a) (hne : q ≠ p)
    (hg : strictRest H a A b B p q) : blockSum H a A b B p q = 0 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := o.dist
  have e := column_min o.mat hne a {a,A,b,B} (by simp) (by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · simp [change7,gap]
    · simp [change7,gap,o.row]
    · exact level_delta hp hq
    · simpa only [change7,gap,o.flip.row] using level_delta hp hq)
    (fun i hi => hg i (mem_compl.mpr hi))
  rw [sum_insert (by simp [o.aa,h₁,h₂]),sum_insert (by simp [h₃,h₄]),sum_pair o.bb] at e
  unfold blockSum
  linear_combination e

private lemma TwoPairs.block_pause (o : TwoPairs H a A b B) (hp : p ∈ floorSet H b a)
    (hq : q ∈ floorSet H b a) (hne : q ≠ p)
    (hi : i ∈ rest7 a A b B) (he : change7 H a i q p = 0)
    (hg : ∀ j ∈ rest7 a A b B, j ≠ i → 0 < change7 H a j q p) :
    blockSum H a A b B p q + lc7 H i q / lc7 H i p = 0 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := o.dist
  have e := column_min o.mat hne a (insert i {a,A,b,B}) (by simp) (by
    intro j hj
    simp only [mem_insert,mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl
    · exact he
    · simp [change7,gap]
    · simp [change7,gap,o.row]
    · exact level_delta hp hq
    · simpa only [change7,gap,o.flip.row] using level_delta hp hq)
    (fun j hj => hg j (mem_compl.mpr (fun h => hj (mem_insert_of_mem h))) (fun e => hj (by simp [e])))
  rw [sum_insert (mem_compl.mp hi),sum_insert (by simp [o.aa,h₁,h₂]),
    sum_insert (by simp [h₃,h₄]),sum_pair o.bb] at e
  unfold blockSum
  linear_combination e



private lemma high_two (h : CHad H) (hxy : i ≠ j) (hp : 0 < change7 H a i q p)
    (he : change7 H a j q p = change7 H a i q p)
    (hg : ∀ l, l ≠ i → l ≠ j → change7 H a l q p < change7 H a i q p) :
    code7 H i j p = -code7 H i j q := by
  have hpq : p ≠ q := by rintro rfl; simp [change7] at hp
  have e := column_min h hpq i {i,j} (by simp) (by
    intro l hl
    simp only [mem_insert,mem_singleton] at hl
    unfold change7 gap at he ⊢
    rcases hl with rfl | rfl <;> linarith) (by
    intro l hl
    simp only [mem_insert,mem_singleton,not_or] at hl
    have := hg l hl.1 hl.2
    unfold change7 gap at this ⊢
    linarith)
  rw [sum_pair hxy] at e
  have hn := lnz7 h
  unfold code7
  field_simp [hn] at e ⊢
  linear_combination e

private lemma TwoPairs.peak (o : TwoPairs H a A b B) {x y z}
    (hp : p ∈ floorSet H b a) (hq : q ∈ floorSet H b a)
    (e : rest7 a A b B = {x,y,z}) (hxy : x ≠ y) (hx : 0 < change7 H a x q p)
    (hy : change7 H a y q p = change7 H a x q p) (hz : change7 H a z q p = 0) :
    code7 H x y p = -code7 H x y q := by
  apply high_two o.mat hxy hx hy
  intro l h₁ h₂
  by_cases hl : l ∈ rest7 a A b B
  · rw [e,mem_insert,mem_insert,mem_singleton] at hl
    grind only
  simp only [rest7,mem_compl,not_not,mem_insert,mem_singleton] at hl
  rcases hl with rfl | rfl | rfl | rfl
  · simpa [change7,gap] using hx
  · simpa [change7,gap,o.row] using hx
  · exact (level_delta hp hq).trans_lt hx
  · simpa only [change7,gap,o.flip.row] using (level_delta hp hq).trans_lt hx

private lemma TwoPairs.next_strict (o : TwoPairs H a A b B) (hp : p ∈ floorSet H b a)
    (hq : q ∈ floorSet H b a) (hr : r ∈ floorSet H b a)
    (h₁ : goesUp H a A b B p q) (h₂ : goesUp H a A b B q r)
    (hn : ¬ strictRest H a A b B p q) : strictRest H a A b B q r := by
  obtain ⟨z,hz,hz₁,hg⟩ := o.pause hp hq h₁ hn
  have hs := card_erase_of_mem hz
  rw [o.rest] at hs
  obtain ⟨x,y,hxy,e⟩ := card_eq_two.mp hs
  have hx := mem_erase.mp (show x ∈ (rest7 a A b B).erase z by rw [e]; simp)
  have hy := mem_erase.mp (show y ∈ (rest7 a A b B).erase z by rw [e]; simp)
  have he : rest7 a A b B = {x,y,z} := by
    rw [← insert_erase hz,e]
    ext l
    simp only [mem_insert,mem_singleton]
    tauto
  have hx₁ := hg x hx.2 hx.1
  have hy₁ := (tied_move (o.tie hp hq he) hx₁ hz₁.le).1
  have ht := o.tie hq hr he
  have hu := o.tie hp hr he
  simp only [change_sub H a _ p q r, change_rev H a _ q p,sub_neg_eq_add] at hu
  have hv : change7 H a x r q = change7 H a y r q := by
    rw [hy₁,hz₁,add_zero] at hu
    have ht' := tied_translate hx₁ hu (by simpa using ht)
    exact add_right_cancel ht'
  by_contra hh
  obtain ⟨i,hi,hi₀,hg'⟩ := o.pause hq hr h₂ hh
  have hxi : x ≠ i := by
    rintro rfl
    have := hg' y hy.2 hxy.symm
    linarith
  have hxr := hg' x hx.2 hxi
  have hiz : i = z := by
    rw [he,mem_insert,mem_insert,mem_singleton] at hi
    grind only
  subst i
  have e₁ := o.peak hp hq he hxy hx₁ hy₁ hz₁
  have e₂ := o.peak hq hr he hxy hxr hv.symm hi₀
  have e₃ := o.peak hp hr he hxy (by unfold change7 at *; linarith)
    (by unfold change7 at *; linarith) (by unfold change7 at *; linarith)
  apply mul_ne_zero ne_two_k7 (cnz7 o.mat x y p)
  linear_combination e₁ - e₂ + e₃



private lemma strict_inv : strictRest (invertEntries H) b B a A q p ↔
    ∀ i ∈ rest7 a A b B, 0 < change7 H b i q p := by
  rw [strictRest,rest_flip (a := b) (A := B) (b := a) (B := A)]
  simp only [change7,gap,wt_neg]
  constructor <;> intro h i hi <;> linarith [h i hi]

/-- An outer column cannot lie below the initial end in one coordinate and above the final end in
another. -/
private lemma TwoPairs.side (o : TwoPairs H a A b B) (hp : p ∈ floorSet H b a)
    (hr : r ∈ floorSet H b a) (hs : strictRest H a A b B p r) (hk : k ∉ floorSet H b a) :
    strictRest H a A b B p k ∨ strictRest (invertEntries H) b B a A r k := by
  rw [strict_inv]
  unfold strictRest
  by_contra! hn
  obtain ⟨⟨x,hx,hx'⟩,⟨y,hy,hy'⟩⟩ := hn
  have dx := hs x hx
  have dy := hs y hy
  have t := low_delta hp hk
  have tr := low_delta hr hk
  have lo : change7 H a b k p < change7 H a y k p := by
    have he := level_delta hp hr
    unfold change7 gap at hy' dy he ⊢; linarith
  have up : 0 < change7 H a x r k := by unfold change7 at hx' dx ⊢; linarith
  have up' : change7 H a b r k < change7 H a x r k := by
    rw [change_rev H a b k r]; linarith
  obtain ⟨z,hz,hzy,h₁⟩ := o.extreme y (t.trans lo) lo
  obtain ⟨w,hw,hwx,h₂⟩ := o.extreme x up up'
  have hxy : x ≠ y := by rintro rfl; linarith
  have hzx : z ≠ x := by rintro rfl; linarith
  have hwy : w ≠ y := by
    rintro rfl
    unfold change7 gap at h₂ up hy' tr
    linarith
  have he : rest7 a A b B = {x,y,z} := by
    symm
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff,hx,hy,hz]
    · rw [o.rest,card_eq_three.mpr ⟨x,y,z,hxy,hzx.symm,hzy.symm,rfl⟩]
  have hwz : w = z := by rw [he,mem_insert,mem_insert,mem_singleton] at hw; grind only
  subst w
  have dz := hs z hz
  obtain ⟨j,hj,hjz,hj'⟩ := o.extreme z dz ((level_delta hp hr).trans_lt dz)
  rw [he,mem_insert,mem_insert,mem_singleton] at hj
  rcases hj with rfl | rfl | rfl
  · unfold change7 at hj' h₁ h₂ lo t hx'; linarith
  · unfold change7 gap at hj' h₁ h₂ up hy' tr; linarith
  · contradiction

private lemma TwoPairs.back (o : TwoPairs H a A b B) (hp : p ∈ floorSet H b a)
    (hr : r ∈ floorSet H b a) (hs : strictRest H a A b B p r)
    (hk : k ∉ floorSet H b a) (hx : ¬ strictRest H a A b B p k) :
    code7 H b B k = -code7 H b B r := by
  have he := (o.side hp hr hs hk).resolve_left hx
  have h₁ := o.flip.inv.isolate (p := r) (q := k) (by
    have ht := low_delta hr hk
    simp only [change7,gap,wt_neg] at ht ⊢
    linarith) he
  rw [code7_neg,code7_neg,← inv_neg] at h₁
  exact inv_injective h₁

private lemma TwoPairs.front (o : TwoPairs H a A b B) (hp : p ∈ floorSet H b a)
    (hk : k ∉ floorSet H b a) (hx : strictRest H a A b B p k) :
    code7 H a A k = -code7 H a A p := o.isolate (low_delta hp hk) hx



private noncomputable def stalled (H : Matrix (ZMod 7) (ZMod 7) ℂ) (a A b B p : ZMod 7) := by
  classical
  exact (floorSet H b a)ᶜ.filter fun k => ¬strictRest H a A b B p k

private lemma stalled_mem : k ∈ stalled H a A b B p ↔
    k ∉ floorSet H b a ∧ ¬strictRest H a A b B p k := by
  classical
  simp [stalled]

private lemma remaining_sum {L : Finset (ZMod 7)} (hc : L.card = 2 ∨ L.card = 3)
    (hu : u ∉ L) (hv : v ∉ L) (hne : u ≠ v)
    (w : ZMod 7 → k7) (hs : ∑ j, w j = 0)
    (ht : ∀ j ∈ L, w j = w p)
    (hg : ∀ j ∉ L, j ≠ u → j ≠ v → w j = -w p) :
    w u + w v + (if L.card = 2 then -w p else w p) = 0 := by
  have he := (sum_add_sum_compl L w).trans hs
  have hsub : ({u,v} : Finset _) ⊆ Lᶜ := by simp [insert_subset_iff,hu,hv]
  have hrest (j) (hj : j ∈ Lᶜ \ {u,v}) : w j = -w p := by
    simp only [mem_sdiff,mem_compl,mem_insert,mem_singleton,not_or] at hj
    exact hg j hj.1 hj.2.1 hj.2.2
  rw [← sum_sdiff hsub,sum_eq_card_nsmul ht,sum_eq_card_nsmul hrest,
    card_sdiff_of_subset hsub,card_eq_two.mpr ⟨u,v,hne,rfl⟩,card_compl,ZMod.card,
    sum_pair hne,nsmul_eq_mul,nsmul_eq_mul] at he
  rcases hc with hc | hc <;> norm_num [hc] at he ⊢ <;> linear_combination he

private structure LastTwo (H : Matrix (ZMod 7) (ZMod 7) ℂ) (a A b B p u v : ZMod 7) : Prop where
  apart : u ≠ v
  lowU : u ∉ floorSet H b a
  lowV : v ∉ floorSet H b a
  stallU : ¬strictRest H a A b B p u
  stallV : ¬strictRest H a A b B p v
  others : ∀ k ∉ floorSet H b a, k ≠ u → k ≠ v → strictRest H a A b B p k
  cu : (code7 H a A u)^2 ≠ (code7 H a A p)^2
  cv : (code7 H a A v)^2 ≠ (code7 H a A p)^2
  diff : (code7 H a A u)^2 ≠ (code7 H a A v)^2

private lemma TwoPairs.two_left (o : TwoPairs H a A b B) (hp : p ∈ floorSet H b a)
    (hc : (floorSet H b a).card ≤ 3) (hs : (stalled H a A b B p).card ≤ 2)
    (ht : ∀ j ∈ floorSet H b a, code7 H a A j = code7 H a A p) :
    ∃ u v, LastTwo H a A b B p u v := by
  have hl := floor_bound o.mat b a
  have hc' : (floorSet H b a).card = 2 ∨ (floorSet H b a).card = 3 := by omega
  obtain ⟨D,hsub,hd,he⟩ := exists_subsuperset_card_eq
    (show stalled H a A b B p ⊆ (floorSet H b a)ᶜ from fun j hj =>
      mem_compl.mpr (stalled_mem.mp hj).1) hs (by rw [card_compl,ZMod.card]; omega)
  obtain ⟨u,v,huv,rfl⟩ := card_eq_two.mp he
  have hu : u ∉ floorSet H b a := mem_compl.mp (hd (by simp))
  have hv : v ∉ floorSet H b a := mem_compl.mp (hd (by simp))
  have he' (k) (hk : k ∉ floorSet H b a) (hku : k ≠ u) (hkv : k ≠ v) :
      strictRest H a A b B p k := by
    by_contra hn
    have := hsub (stalled_mem.mpr ⟨hk,hn⟩)
    simp [hku,hkv] at this
  let w := code7 H a A
  have hn (i) : w i ≠ 0 := cnz7 o.mat _ _ _
  obtain ⟨h₁,h₂⟩ := codes_sum o.mat o.aa o.row.symm
  have hg (k) (hk : k ∉ floorSet H b a) (hku : k ≠ u) (hkv : k ≠ v) : w k = -w p :=
    o.front hp hk (he' k hk hku hkv)
  let x := if (floorSet H b a).card = 2 then -w p else w p
  have hx : x^2 = (w p)^2 := by unfold x; split <;> simp
  have hx' : x ≠ 0 := by unfold x; split <;> simp [hn]
  have h₃ : w u + w v + x = 0 := remaining_sum hc' hu hv huv w h₁ ht hg
  have h₄ : (w u)⁻¹ + (w v)⁻¹ + x⁻¹ = 0 := by
    simpa only [x,apply_ite Inv.inv,inv_neg] using
      remaining_sum (p := p) hc' hu hv huv (fun j => (w j)⁻¹) h₂
        (fun j hj => congrArg Inv.inv (ht j hj))
        (fun j hj hku hkv => by rw [hg j hj hku hkv,inv_neg])
  have h₅ := three_distinct_squares (hn u) hx' (hn v)
    (by linear_combination h₃) (by linear_combination h₄)
  have h₆ := three_distinct_squares (hn v) hx' (hn u)
    (by linear_combination h₃) (by linear_combination h₄)
  rw [hx] at h₅ h₆
  refine ⟨u,v,huv,hu,hv,?_,?_,he',h₅,h₆,three_distinct_squares (hn u) (hn v) hx' h₃ h₄⟩
  · exact fun hu' => h₅ (by rw [show w u = -w p from o.front hp hu hu',neg_sq])
  · exact fun hv' => h₆ (by rw [show w v = -w p from o.front hp hv hv',neg_sq])



private lemma LastTwo.three (l : LastTwo H a A b B p u v) (o : TwoPairs H a A b B)
    (hi : i ∈ rest7 a A b B)
    (hsub : floorSet H i a ⊆ {p,u,v}) :
    floorSet H i a = {p,u,v} := by
  have he := floor_bound o.mat i a
  have hne : (floorSet H i a).card ≠ 2 := by
    intro eq
    obtain ⟨x,y,hxy,e⟩ := card_eq_two.mp eq
    have ht := o.equal_code hi hxy e
    have hx := hsub (show x ∈ floorSet H i a by rw [e]; simp)
    have hy := hsub (show y ∈ floorSet H i a by rw [e]; simp)
    simp only [mem_insert,mem_singleton] at hx hy
    have hu := l.cu
    have hv := l.cv
    have hd := l.diff
    grind only
  apply eq_of_subset_of_card_le hsub
  have := card_insert_le p ({u,v} : Finset _)
  rw [card_eq_two.mpr ⟨u,v,l.apart,rfl⟩] at this
  omega

private lemma LastTwo.both (l : LastTwo H a A b B p u v) (o : TwoPairs H a A b B)
    (hi : i ∈ rest7 a A b B)
    (hpos : ∀ j ∈ floorSet H b a, j ≠ p → 0 < change7 H a i j p) :
    change7 H a i u p = 0 ∧ change7 H a i v p = 0 := by
  have he : floorSet H i a = {p,u,v} := by
    apply l.three o hi
    intro j hj
    by_contra hn
    simp only [mem_insert,mem_singleton,not_or] at hn
    have hj' : 0 < change7 H a i j p := by
      by_cases hk : j ∈ floorSet H b a
      · exact hpos j hk hn.1
      exact l.others j hk hn.2.1 hn.2.2 i hi
    exact hj'.not_ge (sub_nonpos.mpr (floor_mem.mp hj p))
  have hp' : p ∈ floorSet H i a := by rw [he]; simp
  exact ⟨level_delta hp' (by rw [he]; simp), level_delta hp' (by rw [he]; simp)⟩

private lemma LastTwo.eq_wt (l : LastTwo H a A b B p u v) (o : TwoPairs H a A b B)
    (hp : p ∈ floorSet H b a) (hr : r ∈ floorSet H b a)
    (hs : strictRest H a A b B p r)
    (hf : ∀ i ∈ rest7 a A b B, change7 H a i u p = 0 ∧ change7 H a i v p = 0) :
    wt Hᵀ u = wt Hᵀ v := by
  have hu := o.back hp hr hs l.lowU l.stallU
  have hv := o.back hp hr hs l.lowV l.stallV
  have same (i) (hi : i ∈ rest7 a A b B) : change7 H a i u v = 0 := by
    rw [change_sub H a i v p u,(hf i hi).1,(hf i hi).2,sub_self]
  have h₁ : change7 H a b u v = 0 := by
    have h₀ : code7 H b B u ≠ -code7 H b B v := by
      intro he
      apply mul_ne_zero ne_two_k7 (cnz7 o.mat b B r)
      linear_combination hu + hv - he
    rcases lt_trichotomy 0 (change7 H a b u v) with hh|hh|hh
    · have e := o.flip.isolate (p := u) (q := v) (by
        unfold change7 gap at hh ⊢; linarith) (by
        intro i hi
        rw [rest_flip] at hi
        have := same i hi
        unfold change7 gap at hh this ⊢; linarith)
      exact (h₀ (opp_symm.mp e)).elim
    · exact hh.symm
    · exact (h₀ (o.flip.isolate (by unfold change7 gap at hh ⊢; linarith) (by
        intro i hi
        rw [rest_flip] at hi
        have := same i hi
        unfold change7 gap at hh this ⊢; linarith))).elim
  have h₂ (i) : change7 H a i u v = 0 := by
    by_cases hi : i ∈ rest7 a A b B
    · exact same i hi
    simp only [rest7,mem_compl,not_not,mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · simp [change7,gap]
    · simp [change7,gap,o.row]
    · exact h₁
    · simpa only [change7,gap,o.flip.row] using h₁
  ext i
  have e₁ := h₂ 0
  have e₂ := h₂ i
  simp only [change7,gap,wt_transpose] at e₁ e₂ ⊢
  have h0 : wt H 0 u = wt H 0 v := by simp [wt,o.mat.row0]
  linarith



private lemma LastTwo.sum2 (l : LastTwo H a A b B p u v) (o : TwoPairs H a A b B)
    (hc : (floorSet H b a).card = 2) (hp : p ∈ floorSet H b a)
    (ht : ∀ j ∈ floorSet H b a, code7 H a A j = code7 H a A p) :
    code7 H a A u + code7 H a A v = code7 H a A p ∧
      code7 H a A u * code7 H a A v = (code7 H a A p)^2 := by
  obtain ⟨h₁,h₂⟩ := codes_sum o.mat o.aa o.row.symm
  have hg (k) (hk : k ∉ floorSet H b a) (hku : k ≠ u) (hkv : k ≠ v) :=
    o.front hp hk (l.others k hk hku hkv)
  have h₃ := remaining_sum (Or.inl hc) l.lowU l.lowV l.apart _ h₁ ht hg
  have h₄ := remaining_sum (p := p) (Or.inl hc) l.lowU l.lowV l.apart _ h₂
    (fun i hi => congrArg Inv.inv (ht i hi))
    (fun i hi hu hv => by rw [hg i hi hu hv,inv_neg])
  simp only [hc,ite_true,← sub_eq_add_neg,sub_eq_zero] at h₃ h₄
  field_simp [cnz7 o.mat] at h₄
  exact ⟨h₃,by linear_combination (code7 H a A p) * h₃ - h₄⟩

private lemma equal_three_ratio {x y z t u v : k7}
    (ht : t ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (hs : u+v=t) (hm : u*v=t^2) (he : x + (y+z) = 0)
    (he' : x/t + (y/u + z/v) = 0) : t*z = v*y := by
  have e : x + (y * (v/t) + z * (u/t)) = 0 := by
    have hv' : v/t = t/u := by field_simp; linear_combination hm
    have hu' : u/t = t/v := by field_simp; linear_combination hm
    rw [hv',hu']
    convert congrArg (t * ·) he' using 1 <;> field_simp; ring
  field_simp at e
  have e' : u*y + v*z = 0 := by linear_combination t*he - e + (y+z)*hs
  apply mul_left_cancel₀ hv
  linear_combination t*e' + y*(hm - (v+t)*hs)

private lemma three_col_false {f j x : k7} (hf : f ≠ 0) (hj : j ≠ 0) (hx : x ≠ 0)
    (he : f + f*x^2 + j + j + 3*(f*x) = 0)
    (hi : f⁻¹ + (f*x^2)⁻¹ + j⁻¹ + j⁻¹ + 3*(f*x)⁻¹ = 0)
    (hs : x^2 + 1 = x) : False := by
  have h₁ : 4*f*x + 2*j = 0 := by linear_combination he - f*hs
  have h₂ : 4*j + 2*f*x = 0 := by
    field_simp at hi
    apply mul_left_cancel₀ hx
    linear_combination hi - j*hs
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero ne_two_k7 ne_three_k7) hf) hx
  linear_combination 2*h₁ - h₂

private lemma TwoPairs.full_sum (o : TwoPairs H a A b B) (w : ZMod 7 → k7) (hs : ∑ i, w i = 0)
    {x : k7} (hx : ∀ i ∈ rest7 a A b B, w i = x) :
    w a + w A + w b + w B + 3*x = 0 := by
  obtain ⟨h1,h2,h3,h4⟩ := o.dist
  have he := (sum_compl_add_sum (rest7 a A b B) w).trans hs
  rw [sum_eq_card_nsmul hx,o.rest,nsmul_eq_mul,rest7,compl_compl,
    sum_insert (by simp [o.aa,h1,h2]),sum_insert (by simp [h3,h4]),sum_pair o.bb] at he
  norm_num at he
  linear_combination he



private lemma cross_codes (h : CHad H) (i j u v) :
    code7 Hᵀ u v j / code7 Hᵀ u v i = code7 H i j v / code7 H i j u := by
  have ht (i j) : lc7 Hᵀ i j = lc7 H j i := rfl
  simp only [code7,ht]
  field_simp [lnz7 h]

private lemma LastTwo.false2 (l : LastTwo H a A b B p u v) (o : TwoPairs H a A b B)
    (he : floorSet H b a = {p,r}) (hpr : p ≠ r)
    (hs : strictRest H a A b B p r)
    (ht : ∀ j ∈ floorSet H b a, code7 H a A j = code7 H a A p) : False := by
  have hp : p ∈ floorSet H b a := by rw [he]; simp
  have hr : r ∈ floorSet H b a := by rw [he]; simp
  have h₁ (i) (hi : i ∈ rest7 a A b B) : floorSet H i a = {p,u,v} := by
    apply l.three o hi
    intro k hk
    by_contra hn
    simp only [mem_insert,mem_singleton,not_or] at hn
    have hh : 0 < change7 H a i k p := by
      by_cases h : k ∈ floorSet H b a
      · rw [he,mem_insert,mem_singleton] at h
        rw [h.resolve_left hn.1]
        exact hs i hi
      exact l.others k h hn.2.1 hn.2.2 i hi
    exact hh.not_ge (sub_nonpos.mpr (floor_mem.mp hk p))
  have hw := l.eq_wt o hp hr hs (fun i hi => l.both o hi fun j hj hjp => by
    rw [he,mem_insert,mem_singleton] at hj
    rw [hj.resolve_left hjp]
    exact hs i hi)
  have hu := l.lowU
  have hv := l.lowV
  have hpu : p ≠ u := ne_of_mem_of_not_mem hp hu
  have hpv : p ≠ v := ne_of_mem_of_not_mem hp hv
  let w := code7 H a A
  let f := code7 Hᵀ u v
  let x := w v / w p
  have wn (i) : w i ≠ 0 := cnz7 o.mat _ _ _
  have fn (i) : f i ≠ 0 := cnz7 o.mat.transpose _ _ _
  have xn : x ≠ 0 := div_ne_zero (wn v) (wn p)
  obtain ⟨e₁,e₂⟩ := l.sum2 o (by rw [he,card_eq_two.mpr ⟨p,r,hpr,rfl⟩]) hp ht
  change w u + w v = w p at e₁
  change w u * w v = (w p)^2 at e₂
  have fx : x^2 + 1 = x := by
    unfold x
    field_simp [wn]
    linear_combination w v * e₁ - e₂
  have fb : f B = f b := by
    have hb := cross_codes o.mat b B u v
    rw [o.back hp hr hs hu l.stallU, o.back hp hr hs hv l.stallV, div_self
      (neg_ne_zero.mpr (cnz7 o.mat _ _ _))] at hb
    exact (div_eq_one_iff_eq (fn b)).mp hb
  have fa : f A = f a * x^2 := by
    have h := cross_codes o.mat a A u v
    change f A / f a = w v / w u at h
    rw [mul_comm (f a)]
    apply (div_eq_iff (fn a)).mp
    rw [h]
    unfold x
    field_simp [wn]
    linear_combination -e₂
  have ff (i) (hi : i ∈ rest7 a A b B) : f i = f a * x := by
    have hia : i ≠ a := by simp [rest7] at hi; exact hi.1
    have hiA : i ≠ A := by simp [rest7] at hi; exact hi.2.1
    have s₁ := low_sum7 o.mat i a hia
    have s₂ := low_sum7 o.mat i A hiA
    have hi' : floorSet H i A = {p,u,v} := by simpa [floorSet,gap,o.row] using h₁ i hi
    rw [h₁ i hi,sum_insert (by simp [hpu,hpv]),sum_pair l.apart] at s₁
    rw [hi',sum_insert (by simp [hpu,hpv]),sum_pair l.apart] at s₂
    have hi'' (j) : code7 H A i j = code7 H a i j / w j := by
      unfold w code7
      field_simp [lnz7 o.mat]
    simp only [hi''] at s₂
    have hz := equal_three_ratio (wn p) (wn u) (wn v) e₁ e₂ s₁ s₂
    rw [mul_comm (f a)]
    apply (div_eq_iff (fn a)).mp
    rw [show f i / f a = _ from cross_codes o.mat a i u v]
    unfold x
    field_simp [wn,cnz7 o.mat]
    linear_combination hz
  have hcc := codes_sum o.mat.transpose l.apart hw
  have m := o.full_sum f hcc.1 ff
  have n := o.full_sum (fun i => (f i)⁻¹) hcc.2 (fun i hi => congrArg Inv.inv (ff i hi))
  rw [fa,fb] at m n
  exact three_col_false (fn a) (fn b) xn m n fx



private lemma TwoPairs.bad_two (o : TwoPairs H a A b B) (he : floorSet H b a = {p,r})
    (hpr : p ≠ r) (hs : strictRest H a A b B p r) :
    2 < (stalled H a A b B p).card := by
  have hp : p ∈ floorSet H b a := by rw [he]; simp
  have ht (j) (hj : j ∈ floorSet H b a) : code7 H a A j = code7 H a A p := by
    rw [he,mem_insert,mem_singleton] at hj
    rcases hj with rfl | rfl
    · rfl
    have he' : floorSet H b A = {p,j} := by simpa [floorSet,gap,o.row] using he
    have h₁ := low_sum7 o.mat b a o.dist.1.symm
    have h₂ := low_sum7 o.mat b A o.dist.2.2.1.symm
    rw [he,sum_pair hpr] at h₁
    rw [he',sum_pair hpr] at h₂
    exact (code7_equal o.mat h₁ h₂).symm
  by_contra! hn
  obtain ⟨u,v,l⟩ := o.two_left hp (by rw [he,card_eq_two.mpr ⟨p,r,hpr,rfl⟩]; decide) hn ht
  exact l.false2 o he hpr hs ht

private lemma TwoPairs.sep2 (o : TwoPairs H a A b B)
    (he : floorSet H b a = {p,r}) (hpr : p ≠ r) (hg : goesUp H a A b B p r) : False := by
  have hp : p ∈ floorSet H b a := by rw [he]; simp
  have hr : r ∈ floorSet H b a := by rw [he]; simp
  have strict : strictRest H a A b B p r := by
    by_contra hn
    obtain ⟨i,hi,he',hg'⟩ := o.pause hp hr hg hn
    have h₁ := o.block_pause hp hr hpr.symm hi he' hg'
    have e (s t) (hs : wt H s = wt H a) (ht : wt H t = wt H b) :
        lc7 H s r / lc7 H s p + lc7 H t r / lc7 H t p = 0 := by
      have hne : t ≠ s := fun h => o.diff (by rw [← hs, ← ht, h])
      have hef : floorSet H t s = {p,r} := by simpa [floorSet,gap,hs,ht] using he
      have hu := low_sum7 o.mat t s hne
      rw [hef,sum_pair hpr] at hu
      have hlt := lnz7 o.mat
      unfold code7 at hu
      field_simp [hlt] at hu ⊢
      linear_combination hu
    apply div_ne_zero (lnz7 o.mat i r) (lnz7 o.mat i p)
    unfold blockSum at h₁
    linear_combination h₁ - e a b rfl rfl - e A B o.row o.flip.row
  have ha := o.bad_two he hpr strict
  have he' : floorSet (invertEntries H) a b = {r,p} := by
    rw [floor_neg,he,pair_comm]
  have strict' : strictRest (invertEntries H) b B a A r p := by
    rw [strict_inv]
    intro i hi
    have h₁ := strict i hi
    have h₂ := level_delta hp hr
    unfold change7 gap at h₁ h₂ ⊢
    linarith
  have hb := o.flip.inv.bad_two he' hpr.symm strict'
  have hsub : stalled H a A b B p ∪ stalled (invertEntries H) b B a A r ⊆
      (floorSet H b a)ᶜ := by
    intro k hk
    rw [mem_union,stalled_mem,stalled_mem,floor_neg] at hk
    exact mem_compl.mpr (hk.elim And.left And.left)
  have hd : Disjoint (stalled H a A b B p) (stalled (invertEntries H) b B a A r) := by
    apply disjoint_left.mpr
    intro k h₁ h₂
    have hk := stalled_mem.mp h₁
    exact (stalled_mem.mp h₂).2 ((o.side hp hr strict hk.1).resolve_left hk.2)
  have hlt := card_le_card hsub
  rw [card_union_of_disjoint hd,card_compl,ZMod.card] at hlt
  have hl := floor_bound o.mat b a
  omega

private lemma TwoPairs.no_two (o : TwoPairs H a A b B) (hs : separated7 H a b)
    (hc : (floorSet H b a).card = 2) : False := by
  obtain ⟨p,r,hpr,he⟩ := card_eq_two.mp hc
  have hp : p ∈ floorSet H b a := by rw [he]; simp
  have hr : r ∈ floorSet H b a := by rw [he]; simp
  have hn := hs p hp r hr hpr
  rcases le_total (∑ i ∈ rest7 a A b B, gap H i a p)
      (∑ i ∈ rest7 a A b B, gap H i a r) with h | h
  · exact o.sep2 he hpr (o.rise hp hr hn h)
  rw [pair_comm] at he
  exact o.sep2 he hpr.symm (o.rise hr hp hn.symm h)



private lemma rank_three_layer {x y z a b c u v w : k7}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (h₁ : x + (y+z) = 0) (h₂ : a + (b+c) = 0)
    (h₃ : x*u + (y*v + z*w) = 0) (h₄ : a*u + (b*v + c*w) = 0) :
    (u = v ∧ u = w) ∨ (a/x = b/y ∧ a/x = c/z) := by
  by_cases e : u = v
  · left
    refine ⟨e,?_⟩
    apply mul_left_cancel₀ hz
    linear_combination u*h₁ - h₃ - y*e
  right
  have he : a*y = b*x := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr e)
    linear_combination (x+y)*h₄ - (a+b)*h₃ - (c*w)*h₁ + (z*w)*h₂
  constructor
  · field_simp
    linear_combination he
  · field_simp
    linear_combination a*h₁ - x*h₂ - he

private lemma TwoPairs.rank (o : TwoPairs H a A b B)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (he : floorSet H b a = {p,q,r}) :
    (code7 H a A p = code7 H a A q ∧ code7 H a A p = code7 H a A r) ∨
    (code7 H b B p = code7 H b B q ∧ code7 H b B p = code7 H b B r) := by
  have row (u v) (hu : wt H u = wt H a) (hv : wt H v = wt H b) :
      code7 H u v p + (code7 H u v q + code7 H u v r) = 0 := by
    have hne : v ≠ u := fun e => o.diff (by rw [← hu,← hv,e])
    have he' : floorSet H v u = {p,q,r} := by simpa [floorSet,gap,hu,hv] using he
    have h := low_sum7 o.mat v u hne
    rw [he',sum_insert (by simp [hpq,hpr]),sum_pair hqr] at h
    exact h
  have hh (t j) : code7 H A t j = code7 H a t j * (code7 H a A j)⁻¹ := by
    unfold code7
    field_simp [lnz7 o.mat]
  have h₁ := row A b o.row rfl
  have h₂ := row A B o.row o.flip.row
  simp only [hh] at h₁ h₂
  have rel (j) : code7 H b B j = code7 H a B j / code7 H a b j := by
    unfold code7
    field_simp [lnz7 o.mat]
  rcases rank_three_layer (cnz7 o.mat _ _ _) (cnz7 o.mat _ _ _) (cnz7 o.mat _ _ _)
      (row a b rfl rfl) (row a B rfl o.flip.row) h₁ h₂ with h|h
  · exact Or.inl ⟨inv_injective h.1,inv_injective h.2⟩
  · right
    simpa only [rel] using h



private structure ThreeLow (H : Matrix (ZMod 7) (ZMod 7) ℂ) (a A b B p q r : ZMod 7) : Prop where
  base : TwoPairs H a A b B
  eq : floorSet H b a = {p,q,r}
  pq : p ≠ q
  pr : p ≠ r
  qr : q ≠ r
  rise₁ : goesUp H a A b B p q
  rise₂ : goesUp H a A b B q r
  eq₁ : code7 H a A p = code7 H a A q
  eq₂ : code7 H a A p = code7 H a A r

private lemma ThreeLow.mem (g : ThreeLow H a A b B p q r) :
    p ∈ floorSet H b a ∧ q ∈ floorSet H b a ∧ r ∈ floorSet H b a := by simp [g.eq]

private lemma ThreeLow.last (g : ThreeLow H a A b B p q r) :
    strictRest H a A b B p r ∨ strictRest H a A b B q r := by
  obtain ⟨hp,hq,hr⟩ := g.mem
  by_cases he : strictRest H a A b B p q
  · left
    intro i hi
    rw [change_sub H a i p q r,change_rev H a i q p,sub_neg_eq_add]
    exact add_pos_of_nonneg_of_pos (g.rise₂.1 i hi) (he i hi)
  exact Or.inr (g.base.next_strict hp hq hr g.rise₁ g.rise₂ he)

private lemma ThreeLow.outer (g : ThreeLow H a A b B p q r) :
    strictRest H a A b B p r := by
  rcases g.last with he|he
  · exact he
  intro i hi
  rw [change_sub H a i p q r,change_rev H a i q p,sub_neg_eq_add]
  exact add_pos_of_pos_of_nonneg (he i hi) (g.rise₁.1 i hi)

private lemma ThreeLow.row (g : ThreeLow H a A b B p q r) (h : wt H c = wt H b) :
    code7 H a c p + (code7 H a c q + code7 H a c r) = 0 := by
  have he : floorSet H c a = {p,q,r} := by simpa [floorSet,gap,h] using g.eq
  have hs := low_sum7 g.base.mat c a (fun e => g.base.diff (by rw [← h,e]))
  rw [he,sum_insert (by simp [g.pq,g.pr]),sum_pair g.qr] at hs
  exact hs

private lemma ThreeLow.scaled (g : ThreeLow H a A b B p q r)
    (he : code7 H a A p = code7 H a A j) :
    blockSum H a A b B p j / code7 Hᵀ p j a =
    2 + code7 H a b j / code7 H a b p + code7 H a B j / code7 H a B p := by
  have h := g.base.mat
  have hh : code7 Hᵀ p j A / code7 Hᵀ p j a = 1 :=
    (cross_codes h a A p j).trans ((div_eq_one_iff_eq (cnz7 h _ _ _)).mpr he.symm)
  change (code7 Hᵀ p j a + code7 Hᵀ p j A + code7 Hᵀ p j b + code7 Hᵀ p j B) /
    code7 Hᵀ p j a = _
  rw [add_div, add_div, add_div, div_self (cnz7 h.transpose _ _ _), hh,
    cross_codes h a b, cross_codes h a B]
  ring

private lemma ThreeLow.values (g : ThreeLow H a A b B p q r) :
    blockSum H a A b B p q / code7 Hᵀ p q a = 2 ∧
    code7 H b B p = -code7 H b B q ∧ code7 H b B p ≠ code7 H b B r := by
  obtain ⟨hp,hq,hr⟩ := g.mem
  have h := g.base.mat
  have e := g.scaled g.eq₂
  rw [g.base.block hp hr g.pr.symm g.outer,zero_div] at e
  have neg : code7 H a b q / code7 H a b p + code7 H a B q / code7 H a B p = 0 := by
    have h₁ := congrArg (· / code7 H a b p) (g.row (c := b) rfl)
    have h₂ := congrArg (· / code7 H a B p) (g.row g.base.flip.row)
    rw [zero_div,add_div,add_div,div_self (cnz7 h _ _ _)] at h₁ h₂
    linear_combination h₁ + h₂ + e
  have rel (j) : code7 H b B j = code7 H a B j / code7 H a b j := by
    unfold code7
    field_simp [lnz7 h]
  have hn := cnz7 h
  have opp : code7 H b B p = -code7 H b B q := by
    rw [rel p,rel q]
    field_simp [hn] at neg ⊢
    linear_combination neg
  refine ⟨?_,opp,?_⟩
  · rw [g.scaled g.eq₁]
    linear_combination neg
  intro he
  have row (j) : code7 H a B j = code7 H b B j * code7 H a b j :=
    ((div_eq_iff (hn _ _ _)).mp (rel j).symm)
  have h₁ := g.row g.base.flip.row
  rw [row p,row q,row r,← he,opp] at h₁
  apply mul_ne_zero (mul_ne_zero ne_two_k7 (hn b B q)) (hn a b q)
  linear_combination h₁ + (code7 H b B q) * g.row (c := b) rfl



private lemma ThreeLow.endpoints (g : ThreeLow H a A b B p q r) :
    strictRest H a A b B q r ∧ ¬ strictRest H a A b B p q := by
  obtain ⟨hp,hq,hr⟩ := g.mem
  have h : ¬strictRest H a A b B p q := by
    intro hs
    have e := g.values.1
    rw [g.base.block hp hq g.pq.symm hs,zero_div] at e
    exact ne_two_k7 e.symm
  exact ⟨g.base.next_strict hp hq hr g.rise₁ g.rise₂ h,h⟩

private lemma ThreeLow.few (g : ThreeLow H a A b B p q r) :
    (stalled H a A b B p).card ≤ 2 := by
  by_contra! hn
  obtain ⟨X,hX,hc⟩ := exists_subset_card_eq (show 3 ≤ (stalled H a A b B p).card from hn)
  let L := floorSet H b a
  have hl : L.card = 3 := card_eq_three.mpr ⟨p,q,r,g.pq,g.pr,g.qr,g.eq⟩
  have hs : X ⊆ Lᶜ := fun k hk => mem_compl.mpr (stalled_mem.mp (hX hk)).1
  have hc' : (Lᶜ \ X).card = 1 := by rw [card_sdiff_of_subset hs,card_compl,ZMod.card,hc,hl]
  obtain ⟨l,he⟩ := card_eq_one.mp hc'
  let v := code7 H b B
  have aux (w : ZMod 7 → k7) (hw : ∑ i, w i = 0) (h₁ : w p = -w q)
      (h₂ : ∀ i ∈ X, w i = -w r) : w l = 2 * w r := by
    have e := (sum_add_sum_compl L w).trans hw
    rw [← sum_sdiff hs,he,sum_singleton,sum_eq_card_nsmul h₂,nsmul_eq_mul,hc,
      show L = {p,q,r} from g.eq,sum_insert (by simp [g.pq,g.pr]),sum_pair g.qr] at e
    norm_num at e
    linear_combination e - h₁
  have hv (i) (hi : i ∈ X) : v i = -v r := by
    obtain ⟨h₁,h₂⟩ := stalled_mem.mp (hX hi)
    exact g.base.back g.mem.1 g.mem.2.2 g.outer h₁ h₂
  have ho := g.values.2.1
  obtain ⟨s₁,s₂⟩ := codes_sum g.base.mat g.base.bb g.base.flip.row.symm
  have e₁ := aux v s₁ ho hv
  have e₂ := aux (fun i => (v i)⁻¹) s₂ (by simp only [show v p = -v q from ho,inv_neg])
    (fun i hi => by rw [hv i hi,inv_neg])
  have nz (i) : v i ≠ 0 := cnz7 g.base.mat _ _ _
  field_simp [nz] at e₂
  apply mul_ne_zero ne_three_k7 (nz r)
  linear_combination -2*e₁ - e₂

private lemma ThreeLow.hot (g : ThreeLow H a A b B p q r) (l : LastTwo H a A b B p u v)
    (hi : i ∈ rest7 a A b B) (hz : change7 H a i q p = 0) :
    change7 H a i u p = 0 ∨ change7 H a i v p = 0 ∨ floorSet H i a = {p,q} := by
  by_cases hu : change7 H a i u p = 0
  · exact .inl hu
  by_cases hv : change7 H a i v p = 0
  · exact .inr (.inl hv)
  right; right
  have he : ∀ j ∈ floorSet H i a, j = p ∨ j = q ∨ j = u ∨ j = v := by
    intro j hj
    have hh : change7 H a i j p ≤ 0 := sub_nonpos.mpr (floor_mem.mp hj p)
    by_cases h : j ∈ floorSet H b a
    · rw [g.eq,mem_insert,mem_insert,mem_singleton] at h
      rcases h with h|h|h
      · exact .inl h
      · exact .inr (.inl h)
      · exact ((g.outer i hi).not_ge (h ▸ hh)).elim
    by_contra! hn
    exact (l.others j h hn.2.2.1 hn.2.2.2 i hi).not_ge hh
  have hp : p ∈ floorSet H i a := by
    by_contra hn
    have hsub : floorSet H i a ⊆ {p,u,v} := by
      intro j hj
      rcases he j hj with rfl | rfl | rfl | rfl
      · simp
      · exact (hn (floor_mem.mpr (fun k => le_trans (sub_eq_zero.mp hz).symm.le
          (floor_mem.mp hj k)))).elim
      · simp
      · simp
    exact hn (by rw [l.three g.base hi hsub]; simp)
  have hq : q ∈ floorSet H i a :=
    floor_mem.mpr fun k => le_trans (sub_eq_zero.mp hz).le (floor_mem.mp hp k)
  ext j
  simp only [mem_insert,mem_singleton]
  constructor
  · intro hj
    rcases he j hj with h|h|rfl|rfl
    · exact .inl h
    · exact .inr h
    · exact (hu (level_delta hp hj)).elim
    · exact (hv (level_delta hp hj)).elim
  · rintro (rfl | rfl) <;> assumption



private lemma ThreeLow.not_flat (g : ThreeLow H a A b B p q r)
    (hi : i ∉ floorSet H b a) (hf : ∀ j ∈ rest7 a A b B, change7 H a j i p = 0) : False := by
  have hp := g.mem.1
  have h₁ := low_delta hp hi
  have h₂ := g.base.flip.isolate (p := i) (q := p) (by unfold change7 gap at h₁ ⊢; linarith)
    (fun j hj => by
      rw [rest_flip] at hj
      have := hf j hj
      unfold change7 gap at this h₁ ⊢
      linarith)
  have h₃ := g.base.back hp g.mem.2.2 g.outer hi (by
    intro he
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (rest7 a A b B).card by rw [g.base.rest]; decide)
    exact (he j hj).ne' (hf j hj))
  exact g.values.2.2 (by rw [h₂,h₃,neg_neg])

private lemma ThreeLow.false (g : ThreeLow H a A b B p q r) : False := by
  obtain ⟨hp,hq,hr⟩ := g.mem
  have o := g.base
  have ht (j) (hj : j ∈ floorSet H b a) : code7 H a A j = code7 H a A p := by
    rw [g.eq,mem_insert,mem_insert,mem_singleton] at hj
    rcases hj with h|h|h
    · rw [h]
    · rw [h,g.eq₁]
    · rw [h,g.eq₂]
  have hc := card_eq_three.mpr ⟨p,q,r,g.pq,g.pr,g.qr,g.eq⟩
  obtain ⟨u,v,l⟩ := o.two_left hp hc.le g.few ht
  obtain ⟨i,hi,he,hg⟩ := o.pause hp hq g.rise₁ g.endpoints.2
  have hf (j) (hj : j ∈ rest7 a A b B) (hji : j ≠ i) :
      change7 H a j u p = 0 ∧ change7 H a j v p = 0 := by
    apply l.both o hj
    intro k hk hkp
    rw [g.eq,mem_insert,mem_insert,mem_singleton] at hk
    rcases hk.resolve_left hkp with h|h
    · rw [h]; exact hg _ hj hji
    · rw [h]; exact g.outer _ hj
  rcases g.hot l hi he with h|h|h
  · exact g.not_flat l.lowU (fun j hj => by
      by_cases e : j = i
      · rwa [e]
      exact (hf j hj e).1)
  · exact g.not_flat l.lowV (fun j hj => by
      by_cases e : j = i
      · rwa [e]
      exact (hf j hj e).2)
  have hv := g.values.1
  have h₁ := o.block_pause hp hq g.pq.symm hi he hg
  have hia : i ≠ a := by simp [rest7] at hi; exact hi.1
  have eq := low_sum7 o.mat i a hia
  rw [h,sum_pair g.pq] at eq
  have nz := lnz7 o.mat
  have hf' : lc7 H i q / lc7 H i p = - (lc7 H a q / lc7 H a p) := by
    unfold code7 at eq
    field_simp [nz] at eq ⊢
    linear_combination eq
  rw [hf'] at h₁
  have h₂ := (div_eq_iff (cnz7 o.mat.transpose _ _ _)).mp hv
  change blockSum H a A b B p q = 2 * (lc7 H a q / lc7 H a p) at h₂
  apply div_ne_zero (nz a q) (nz a p)
  linear_combination h₁ - h₂



private lemma sorted_three {D : Finset (ZMod 7)} (h : D.card = 3) (f : ZMod 7 → ℝ) :
    ∃ p q r, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ D = {p,q,r} ∧ f p ≤ f q ∧ f q ≤ f r := by
  obtain ⟨p,hp,hm⟩ := exists_min_image D f (card_pos.mp (by omega))
  have hc := card_erase_of_mem hp
  rw [h] at hc
  obtain ⟨q,r,hqr,he⟩ := card_eq_two.mp hc
  have hq := mem_erase.mp (show q ∈ D.erase p by rw [he]; simp)
  have hr := mem_erase.mp (show r ∈ D.erase p by rw [he]; simp)
  have hd : D = {p,q,r} := by rw [← insert_erase hp,he]
  rcases le_total (f q) (f r) with h|h
  · exact ⟨p,q,r,hq.1.symm,hr.1.symm,hqr,hd,hm q hq.2,h⟩
  · rw [pair_comm] at hd
    exact ⟨p,r,q,hr.1.symm,hq.1.symm,hqr.symm,hd,hm r hr.2,h⟩

private lemma up_inv (hp : p ∈ floorSet H b a) (hq : q ∈ floorSet H b a)
    (hg : goesUp H a A b B p q) : goesUp (invertEntries H) b B a A q p := by
  have eq (i) : change7 (invertEntries H) b i p q = change7 H a i q p := by
    have he := level_delta hp hq
    simp only [change7,gap,wt_neg] at he ⊢
    linarith
  simp only [goesUp,eq,rest_flip (a := b) (A := B) (b := a) (B := A)]
  exact hg

private lemma TwoPairs.no_three (o : TwoPairs H a A b B) (hs : separated7 H a b)
    (hc : (floorSet H b a).card = 3) : False := by
  obtain ⟨p,q,r,hpq,hpr,hqr,he,h₁,h₂⟩ := sorted_three hc
    (fun j => ∑ i ∈ rest7 a A b B, gap H i a j)
  have hp : p ∈ floorSet H b a := by rw [he]; simp
  have hq : q ∈ floorSet H b a := by rw [he]; simp
  have hr : r ∈ floorSet H b a := by rw [he]; simp
  have hg := o.rise hp hq (hs p hp q hq hpq) h₁
  have hg' := o.rise hq hr (hs q hq r hr hqr) h₂
  rcases o.rank hpq hpr hqr he with h|h
  · exact ThreeLow.false ⟨o,he,hpq,hpr,hqr,hg,hg',h.1,h.2⟩
  have he' : floorSet (invertEntries H) a b = {r,q,p} := by
    rw [floor_neg,he]
    ext i
    simp only [mem_insert,mem_singleton]
    grind only
  exact ThreeLow.false ⟨o.flip.inv,he',hqr.symm,hpr.symm,hpq.symm,up_inv hq hr hg',
    up_inv hp hq hg,by rw [code7_neg,code7_neg,← h.1,← h.2],by rw [code7_neg,code7_neg,← h.2]⟩

/-- For two double classes, every small extremal layer contains two columns of the same class. -/
private lemma TwoPairs.contains_pair (o : TwoPairs H a A b B)
    (hc : (floorSet H b a).card ≤ 3) :
    ∃ i ∈ floorSet H b a, ∃ j ∈ floorSet H b a, i ≠ j ∧ wt Hᵀ i = wt Hᵀ j := by
  by_contra! hs
  have h := floor_bound o.mat b a
  rcases h.eq_or_lt with he|he
  · exact o.no_two hs he.symm
  · exact o.no_three hs (by omega)

private lemma TwoPairs.opposite (o : TwoPairs H a A b B) :
    ∃ i j, i ≠ j ∧ wt Hᵀ i = wt Hᵀ j := by
  have hd : Disjoint (floorSet H b a) (floorSet H a b) := by
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨k,hk⟩ := diff_nonconstant o.mat o.diff (gap H b a i)
    have h₁ := floor_mem.mp hi k
    have h₂ := floor_mem.mp hj k
    unfold gap at hk h₁ h₂
    exact hk (by linarith)
  have hn := card_le_univ (floorSet H b a ∪ floorSet H a b)
  rw [card_union_of_disjoint hd,ZMod.card] at hn
  by_cases h : (floorSet H b a).card ≤ 3
  · obtain ⟨i,-,j,-,e⟩ := o.contains_pair h
    exact ⟨i,j,e⟩
  obtain ⟨i,-,j,-,e⟩ := o.flip.contains_pair (by omega)
  exact ⟨i,j,e⟩



private lemma two_of_le_five (h : CHad H) (h₂ : ∀ a, (layer H a).card ≤ 2)
    (hc : countLayers H ≤ 5) : ∃ a A b B, TwoPairs H a A b B := by
  classical
  have hdup : ∃ a A, a ≠ A ∧ wt H a = wt H A := by
    by_contra! hn
    have hi : Function.Injective (wt H) := fun i j he =>
      Classical.byContradiction (fun hne => hn i j hne he)
    rw [countLayers,card_image_of_injective _ hi,card_univ,ZMod.card] at hc
    omega
  obtain ⟨a,A,ha,ea⟩ := hdup
  have eq {i j} (hij : i ≠ j) (he : wt H i = wt H j) : layer H i = {i,j} := by
    symm
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff,mem_layer,he]
    rw [card_eq_two.mpr ⟨i,j,hij,rfl⟩]
    exact h₂ _
  have hdup' : ∃ b B, b ∉ layer H a ∧ b ≠ B ∧ wt H b = wt H B := by
    by_contra! hn
    let S := (layer H a)ᶜ
    have hi : Set.InjOn (wt H) ↑S := fun i hmem j _ he =>
      Classical.byContradiction (fun hne => hn i j (mem_compl.mp hmem) hne he)
    have he : wt H a ∉ S.image (wt H) := by
      intro hmem
      obtain ⟨j,hj,e⟩ := mem_image.mp hmem
      exact mem_compl.mp hj ((mem_layer _ _).mpr e)
    have hsub : insert (wt H a) (S.image (wt H)) ⊆ univ.image (wt H) :=
      insert_subset (mem_image_of_mem _ (mem_univ _)) (image_mono _ (subset_univ _))
    have hh := (card_le_card hsub).trans hc
    rw [card_insert_of_notMem he,card_image_iff.mpr hi] at hh
    unfold S at hh
    rw [card_compl,ZMod.card] at hh
    have := h₂ a
    omega
  obtain ⟨b,B,hb,hbB,eb⟩ := hdup'
  have o : TwoPairs H a A b B :=
    ⟨h,eq ha ea,eq hbB eb,ha,hbB,fun e => hb ((mem_layer _ _).mpr e.symm)⟩
  exact ⟨a,A,b,B,o⟩

private lemma less_seven (h : CHad H) (h₂ : ∀ a, (layer H a).card ≤ 2)
    (hc : countLayers H ≤ 5) : countLayers Hᵀ < 7 := by
  classical
  obtain ⟨a,A,b,B,o⟩ := two_of_le_five h h₂ hc
  obtain ⟨i,j,hij,e⟩ := o.opposite
  have hlt : (univ.image (wt Hᵀ)).card < (univ : Finset (ZMod 7)).card := by
    apply lt_of_le_of_ne card_image_le
    intro he
    exact hij ((card_image_iff.mp he) (mem_univ i) (mem_univ j) e)
  rw [card_univ,ZMod.card] at hlt
  exact hlt



private structure Pairs5 (H : Matrix (ZMod 7) (ZMod 7) ℂ) (a A b B : ZMod 7) : Prop
    extends TwoPairs H a A b B where
  single : ∀ i ∈ rest7 a A b B, ∀ j, wt H i = wt H j → i = j

private lemma TwoPairs.rest_image (o : TwoPairs H a A b B) :
    countLayers H = 2 + ((rest7 a A b B).image (wt H)).card := by
  classical
  have eq : univ.image (wt H) =
      insert (wt H a) (insert (wt H b) ((rest7 a A b B).image (wt H))) := by
    ext t
    simp only [mem_image,mem_univ,true_and,mem_insert]
    constructor
    · rintro ⟨i,rfl⟩
      by_cases h : i ∈ rest7 a A b B
      · exact .inr (.inr ⟨i,h,rfl⟩)
      simp only [rest7,mem_compl,not_not,mem_insert,mem_singleton] at h
      have := o.row
      have := o.flip.row
      grind only
    · rintro (rfl|rfl|⟨i,_,rfl⟩)
      · exact ⟨_,rfl⟩
      · exact ⟨_,rfl⟩
      · exact ⟨_,rfl⟩
  have hn : wt H a ∉ (rest7 a A b B).image (wt H) := by
    simp only [mem_image,← mem_layer,o.one,rest7,mem_compl,mem_insert,mem_singleton]
    grind only
  have hn' : wt H b ∉ (rest7 a A b B).image (wt H) := by
    simp only [mem_image,← mem_layer,o.two,rest7,mem_compl,mem_insert,mem_singleton]
    grind only
  rw [countLayers,eq,card_insert_of_notMem (by simp [o.diff,hn]),card_insert_of_notMem hn']
  omega

private lemma pairs_five (h : CHad H) (h₂ : ∀ a, (layer H a).card ≤ 2)
    (hc : countLayers H = 5) : ∃ a A b B, Pairs5 H a A b B := by
  classical
  obtain ⟨a,A,b,B,o⟩ := two_of_le_five h h₂ hc.le
  rw [o.rest_image] at hc
  have hi : Set.InjOn (wt H) ↑(rest7 a A b B) :=
    card_image_iff.mp (by rw [o.rest]; omega)
  refine ⟨a,A,b,B,o,?_⟩
  intro i hmi j hij
  apply hi hmi _ hij
  change j ∈ rest7 a A b B
  by_contra hj
  simp only [rest7,mem_compl,not_not,mem_insert,mem_singleton] at hj
  have hx : wt H i = wt H a ∨ wt H i = wt H b := by
    have := o.row
    have := o.flip.row
    grind only
  simp only [← mem_layer,o.one,o.two,mem_insert,mem_singleton] at hx
  simp only [rest7,mem_compl,mem_insert,mem_singleton] at hmi
  tauto

private lemma Pairs5.flip (o : Pairs5 H a A b B) : Pairs5 H b B a A :=
  ⟨o.toTwoPairs.flip,by rw [rest_flip]; exact o.single⟩

private lemma Pairs5.inv (o : Pairs5 H a A b B) : Pairs5 (invertEntries H) a A b B := by
  refine ⟨o.toTwoPairs.inv,?_⟩
  intro i hi j hh
  exact o.single i hi j (funext fun k => neg_injective (by simpa only [wt_neg] using congrFun hh k))

private lemma floor_same (hp : p ∈ floorSet H b a) (he : wt Hᵀ p = wt Hᵀ q) :
    q ∈ floorSet H b a := by
  apply floor_mem.mpr
  intro t
  have hx := floor_mem.mp hp t
  have hi : wt H b p = wt H b q := congrFun he b
  have hj : wt H a p = wt H a q := congrFun he a
  rwa [gap,← hi,← hj]

variable {I J C x y z m n : ZMod 7}

private lemma Pairs5.has_end (v : Pairs5 Hᵀ i I j J) (o : TwoPairs H a A b B) :
    i ∈ floorSet H b a ∨ j ∈ floorSet H b a := by
  by_contra! h
  have hsub : floorSet H b a ⊆ rest7 i I j J := by
    intro t ht
    simp only [rest7,mem_compl,mem_insert,mem_singleton]
    rintro (rfl|rfl|rfl|rfl)
    · exact h.1 ht
    · exact h.1 (floor_same ht v.row)
    · exact h.2 ht
    · exact h.2 (floor_same ht v.toTwoPairs.flip.row)
  obtain ⟨l,hl,k,_,hne,he⟩ := o.contains_pair ((card_le_card hsub).trans_eq v.rest)
  exact hne (v.single _ (hsub hl) _ he)

private lemma TwoPairs.floor_disj (o : TwoPairs H a A b B)
    (hp : p ∈ floorSet H b a) (hq : p ∈ floorSet H a b) : False := by
  obtain ⟨k,hk⟩ := diff_nonconstant o.mat o.diff (gap H b a p)
  have h₁ := floor_mem.mp hp k
  have h₂ := floor_mem.mp hq k
  unfold gap at hk h₁ h₂
  exact hk (by linarith)

private lemma Pairs5.order (v : Pairs5 Hᵀ i I j J) (o : TwoPairs H a A b B)
    (h : gap Hᵀ j i a ≤ gap Hᵀ j i b) :
    i ∈ floorSet H b a ∧ j ∈ floorSet H a b ∧ gap Hᵀ j i a < gap Hᵀ j i b := by
  have hx := v.has_end o
  have hy := v.has_end o.flip
  have hn : i ∉ floorSet H a b := by
    intro hi
    have hj := hx.resolve_left (fun he => o.floor_disj he hi)
    have he := (low_delta hj (show i ∉ floorSet H b a from fun he => o.floor_disj he hi))
    simp only [change7,gap,wt_transpose] at h he
    linarith
  have hj := hy.resolve_left hn
  have hi := hx.resolve_right (fun he => o.floor_disj he hj)
  have he := low_delta hi (show j ∉ floorSet H b a from fun he => o.floor_disj he hj)
  exact ⟨hi,hj,by simp only [change7,gap,wt_transpose] at he ⊢; linarith⟩



private structure Grid45 (H : Matrix (ZMod 7) (ZMod 7) ℂ) (a A b B c C r i I j J : ZMod 7) : Prop where
  ab : TwoPairs H a A b B
  bc : TwoPairs H b B c C
  ac : TwoPairs H a A c C
  single : rest7 a A c C = {b,B,r}
  col : Pairs5 Hᵀ i I j J
  first : gap Hᵀ j i a ≤ gap Hᵀ j i b
  last : gap Hᵀ j i b ≤ gap Hᵀ j i c

set_option maxHeartbeats 800000 in
private lemma three_pairs_of_four (h : CHad H) (h₂ : ∀ a, (layer H a).card ≤ 2)
    (hc : countLayers H = 4) (f : ZMod 7 → ℝ) :
    ∃ a A b B c C r, TwoPairs H a A b B ∧ TwoPairs H b B c C ∧ TwoPairs H a A c C ∧
      rest7 a A c C = {b,B,r} ∧ f a ≤ f b ∧ f b ≤ f c := by
  classical
  obtain ⟨a,A,b,B,o⟩ := two_of_le_five h h₂ (by omega)
  rw [o.rest_image] at hc
  have hi : ¬ Set.InjOn (wt H) ↑(rest7 a A b B) := by
    intro hin
    rw [card_image_iff.mpr hin,o.rest] at hc
    omega
  unfold Set.InjOn at hi
  push Not at hi
  obtain ⟨c,hc,C,hC,eq,hne⟩ := hi
  have h₃ : layer H c = {c,C} := by
    symm
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff,mem_layer,eq]
    rw [card_eq_two.mpr ⟨c,C,hne,rfl⟩]
    exact h₂ _
  have hr : c ∈ rest7 a A b B := hc
  have hca : wt H c ≠ wt H a := by
    rw [Ne,← mem_layer,o.one]
    simp only [rest7,mem_compl,mem_insert,mem_singleton] at hr
    simp only [mem_insert,mem_singleton]
    tauto
  have hcb : wt H c ≠ wt H b := by
    rw [Ne,← mem_layer,o.two]
    simp only [rest7,mem_compl,mem_insert,mem_singleton] at hr
    simp only [mem_insert,mem_singleton]
    tauto
  let D : Finset (ZMod 7) := {a,b,c}
  have hd : D.card = 3 := card_eq_three.mpr
    ⟨a,b,c,o.dist.1,fun e => hca (by rw [e]),fun e => hcb (by rw [e]),rfl⟩
  have choose (x) (hx : x ∈ D) : ∃ y, layer H x = {x,y} ∧ x ≠ y := by
    simp only [D,mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨A,o.one,o.aa⟩
    · exact ⟨B,o.two,o.bb⟩
    · exact ⟨C,h₃,hne⟩
  have hdif (x y) (hx : x ∈ D) (hy : y ∈ D) (he : x ≠ y) : wt H x ≠ wt H y := by
    simp only [D,mem_insert,mem_singleton] at hx hy
    have := o.diff
    grind only
  obtain ⟨x,y,z,hxy,hxz,hyz,he,h1,h2⟩ := sorted_three hd f
  have hx : x ∈ D := by rw [he]; simp
  have hy : y ∈ D := by rw [he]; simp
  have hz : z ∈ D := by rw [he]; simp
  obtain ⟨X,hX,hxX⟩ := choose _ hx
  obtain ⟨Y,hY,hyY⟩ := choose _ hy
  obtain ⟨Z,hZ,hzZ⟩ := choose _ hz
  have ab : TwoPairs H x X y Y := ⟨h,hX,hY,hxX,hyY,hdif x y hx hy hxy⟩
  have bc : TwoPairs H y Y z Z := ⟨h,hY,hZ,hyY,hzZ,hdif y z hy hz hyz⟩
  have ac : TwoPairs H x X z Z := ⟨h,hX,hZ,hxX,hzZ,hdif x z hx hz hxz⟩
  have hs : ({y,Y} : Finset (ZMod 7)) ⊆ rest7 x X z Z := by
    have ha := ab.dist
    have hb := bc.dist
    simp only [subset_iff,rest7,mem_compl,mem_insert,mem_singleton]
    grind only
  have hr : (rest7 x X z Z \ {y,Y}).card = 1 := by
    rw [card_sdiff_of_subset hs,ac.rest,card_eq_two.mpr ⟨y,Y,hyY,rfl⟩]
  obtain ⟨r,hr⟩ := card_eq_one.mp hr
  refine ⟨x,X,y,Y,z,Z,r,ab,bc,ac,?_,h1,h2⟩
  rw [← sdiff_union_of_subset hs,hr]
  ext t
  simp only [mem_union,mem_insert,mem_singleton]
  tauto

private lemma grid_of_four (h : CHad H) (h₂ : ∀ a, (layer H a).card ≤ 2)
    (hc : countLayers H = 4) (v : Pairs5 Hᵀ i I j J) :
    ∃ a A b B c C r, Grid45 H a A b B c C r i I j J := by
  obtain ⟨a,A,b,B,c,C,r,ab,bc,ac,e,h₁,h₂⟩ := three_pairs_of_four h h₂ hc (gap Hᵀ j i)
  exact ⟨a,A,b,B,c,C,r,ab,bc,ac,e,v,h₁,h₂⟩

private lemma Grid45.inv (g : Grid45 H a A b B c C r i I j J) :
    Grid45 (invertEntries H) c C b B a A r i I j J := by
  refine ⟨g.bc.flip.inv,g.ab.flip.inv,g.ac.flip.inv,rest_flip.trans g.single,g.col.inv,?_,?_⟩
  · have hh := g.last
    simp only [gap,wt_transpose,wt_neg] at hh ⊢
    linarith
  · have hh := g.first
    simp only [gap,wt_transpose,wt_neg] at hh ⊢
    linarith

private lemma Grid45.rev (g : Grid45 H a A b B c C r i I j J) :
    Grid45 (invertEntries H) a A b B c C r j J i I :=
  ⟨g.ab.inv,g.bc.inv,g.ac.inv,g.single,g.col.flip.inv,by
    have hh := g.first; simp only [gap,wt_transpose,wt_neg] at hh ⊢; linarith,by
    have hh := g.last; simp only [gap,wt_transpose,wt_neg] at hh ⊢; linarith⟩

private lemma Grid45.cover (g : Grid45 H a A b B c C r i I j J) (t : ZMod 7) :
    t = a ∨ t = A ∨ t = b ∨ t = B ∨ t = c ∨ t = C ∨ t = r := by
  have h : t ∈ rest7 a A c C ↔ t ∈ ({b,B,r} : Finset _) := by rw [g.single]
  simp only [rest7,mem_compl,mem_insert,mem_singleton] at h
  tauto

private lemma Grid45.apart (g : Grid45 H a A b B c C r i I j J) :
    r ≠ a ∧ r ≠ A ∧ r ≠ b ∧ r ≠ B ∧ r ≠ c ∧ r ≠ C := by
  have hr : r ∈ rest7 a A c C := by rw [g.single]; simp
  simp only [rest7,mem_compl,mem_insert,mem_singleton,not_or] at hr
  have hh := g.ac.rest
  rw [g.single] at hh
  have hn : r ≠ b := by
    rintro rfl
    simp [g.ab.bb.symm] at hh
  have hm : r ≠ B := by
    rintro rfl
    simp [g.ab.bb] at hh
  tauto



private lemma three_pairs_constant (ab : TwoPairs H a A b B)
    (bc : TwoPairs H b B c C) (ac : TwoPairs H a A c C)
    (hs : rest7 a A c C = {b,B,r})
    (hb : gap H b a x = gap H b a y) (hc : gap H c b x = gap H c b y) : wt Hᵀ x = wt Hᵀ y := by
  have cover (t : ZMod 7) : t = a ∨ t = A ∨ t = b ∨ t = B ∨ t = c ∨ t = C ∨ t = r := by
    have h : t ∈ rest7 a A c C ↔ t ∈ ({b,B,r} : Finset _) := by rw [hs]
    simp only [rest7,mem_compl,mem_insert,mem_singleton] at h
    tauto
  have he (t) (ht : t ≠ r) : change7 H a t x y = 0 := by
    rcases cover t with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [change7,gap,ab.row,bc.row,ac.flip.row] at hb hc ⊢ <;> first | contradiction | linarith
  obtain ⟨m,hm,h₁'⟩ := wt_extreme ab.mat a r x y
  obtain ⟨l,hl,h₂'⟩ := wt_extreme ab.mat a r y x
  have h₃ := he m hm
  have h₄ := he l hl
  have hall (t) : change7 H a t x y = 0 := by
    by_cases ht : t = r
    · subst t
      unfold change7 gap at h₃ h₄ ⊢
      linarith
    exact he t ht
  ext t
  have ht := hall t
  have h0 := hall 0
  simp only [change7,gap,wt_transpose] at ht h0 ⊢
  have e0 : wt H 0 x = wt H 0 y := by simp [wt,ab.mat.row0]
  linarith

private lemma Grid45.different (g : Grid45 H a A b B c C r i I j J)
    {x y} (h₁ : x ∈ rest7 i I j J) (hne : x ≠ y)
    (hb : gap H b a x = gap H b a y) (hc : gap H c b x = gap H c b y) : False := by
  apply hne (g.col.single _ h₁ _ (three_pairs_constant g.ab g.bc g.ac g.single hb hc))

private lemma Grid45.interior (g : Grid45 H a A b B c C r i I j J)
    (hx : x ∈ rest7 i I j J) :
    gap H c a i < gap H c a x ∧ gap H c a x < gap H c a j := by
  obtain ⟨l₁,u₁,_⟩ := g.col.order g.ab g.first
  obtain ⟨l₂,u₂,_⟩ := g.col.order g.bc g.last
  have h₁ := floor_mem.mp l₁ x
  have h₂ := floor_mem.mp l₂ x
  have h₃ := floor_mem.mp u₁ x
  have h₄ := floor_mem.mp u₂ x
  have hx' := hx
  simp only [rest7,mem_compl,mem_insert,mem_singleton,not_or] at hx'
  unfold gap at h₁ h₂ h₃ h₄ ⊢
  constructor
  · by_contra! he
    apply g.different hx hx'.1 <;> unfold gap <;> linarith
  · by_contra! he
    apply g.different hx hx'.2.2.1 <;> unfold gap <;> linarith

private lemma Grid45.low (g : Grid45 H a A b B c C r i I j J) :
    floorSet H c a = {i,I} := by
  obtain ⟨hi,hj,_⟩ := g.col.order g.ac (g.first.trans g.last)
  apply Subset.antisymm _ (by simp [insert_subset_iff,hi,floor_same hi g.col.row.symm])
  intro x hx
  by_contra hn
  have hn' : x ∈ rest7 i I j J := by
    simp only [mem_insert,mem_singleton] at hn
    simp only [rest7,mem_compl,mem_insert,mem_singleton]
    rintro (rfl|rfl|rfl|rfl)
    · tauto
    · tauto
    · exact g.ac.floor_disj hx hj
    · exact g.ac.floor_disj (floor_same hx g.col.toTwoPairs.flip.row) hj
  exact (g.interior hn').1.not_ge (floor_mem.mp hx i)

private lemma Grid45.high (g : Grid45 H a A b B c C r i I j J) :
    floorSet H a c = {j,J} := by
  have hh := g.rev.low
  rwa [floor_neg] at hh

private lemma Grid45.bound (g : Grid45 H a A b B c C r i I j J) :
    gap Hᵀ j i a ≤ gap Hᵀ j i r := by
  obtain ⟨_,_,hab⟩ := g.col.order g.ab g.first
  obtain ⟨_,_,hbc⟩ := g.col.order g.bc g.last
  obtain ⟨m,hm,he⟩ := wt_extreme g.ab.mat a r i j
  rcases g.cover m with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [gap,wt_transpose,g.ab.row,g.bc.row,g.ac.flip.row] at he hab hbc ⊢ <;>
    first | contradiction | linarith

private lemma Grid45.low_col (g : Grid45 H a A b B c C r i I j J)
    (hr : gap Hᵀ j i a < gap Hᵀ j i r) :
    floorSet Hᵀ j i = {a,A} := by
  obtain ⟨_,_,hab⟩ := g.col.order g.ab g.first
  obtain ⟨_,_,hbc⟩ := g.col.order g.bc g.last
  have hf : a ∈ floorSet Hᵀ j i := by
    apply floor_mem.mpr
    intro t
    rcases g.cover t with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [gap,wt_transpose,g.ab.row,g.bc.row,g.ac.flip.row] at hab hbc hr ⊢ <;> linarith
  apply Subset.antisymm _ (by simp [insert_subset_iff,hf,floor_same hf g.ab.row.symm])
  intro t ht
  have h := floor_mem.mp ht a
  rcases g.cover t with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [gap,wt_transpose,g.ab.row,g.bc.row,g.ac.flip.row,mem_insert,mem_singleton] at h hab hbc hr ⊢ <;>
    first | tauto | linarith



private lemma TwoPairs.signs (o : TwoPairs H a A b B) (hpq : p ≠ q)
    (he : floorSet H b a = {p,q}) :
    let f := code7 Hᵀ p q
    f a = f A ∧ f b = f B ∧ f b = - f a := by
  intro f
  have opp (x y) (hx : wt H x = wt H a) (hy : wt H y = wt H b) : f y = -f x := by
    have hs := low_sum7 o.mat y x (fun h => o.diff (by rw [← hx,← hy,h]))
    have hh : floorSet H y x = {p,q} := by simpa [floorSet,gap,hx,hy] using he
    rw [hh,sum_pair hpq] at hs
    have hv : f y/f x = -1 := by
      rw [show f y/f x = _ from cross_codes o.mat x y p q,div_eq_iff (cnz7 o.mat _ _ _)]
      linear_combination hs
    simpa using (div_eq_iff (cnz7 o.mat.transpose _ _ _)).mp hv
  have h₁ := opp a b rfl rfl
  have h₂ := opp A b o.row rfl
  have h₃ := opp a B rfl o.flip.row
  exact ⟨neg_injective (h₁.symm.trans h₂),h₁.trans h₃.symm,h₁⟩

private lemma TwoPairs.three_const (o : TwoPairs H a A b B)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (he : floorSet H b a = {p,q,r}) (h : code7 H a A p = code7 H a A q) :
    code7 H a A p = code7 H a A r := by
  have he' : floorSet H b A = {p,q,r} := by simpa [floorSet,gap,o.row] using he
  have h₁ := low_sum7 o.mat b a o.dist.1.symm
  have h₂ := low_sum7 o.mat b A o.dist.2.2.1.symm
  rw [he,sum_insert (by simp [hpq,hpr]),sum_pair hqr] at h₁
  rw [he',sum_insert (by simp [hpq,hpr]),sum_pair hqr] at h₂
  have eq (x) : code7 H a b x = code7 H a A x*code7 H A b x := by
    unfold code7
    field_simp [lnz7 o.mat]
  rw [eq p,eq q,eq r,← h] at h₁
  apply mul_right_cancel₀ (cnz7 o.mat A b r)
  linear_combination code7 H a A p*h₂ - h₁

private lemma TwoPairs.three_const' (o : TwoPairs H a A b B)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (he : floorSet H b a = {p,q,r}) (h : code7 H b B p = code7 H b B q) :
    code7 H b B p = code7 H b B r := by
  have hh := o.inv.flip.three_const hpq hpr hqr (by rw [floor_neg,he])
    (by rw [code7_neg,code7_neg,h])
  simpa only [code7_neg,_root_.inv_inj] using hh

private lemma TwoPairs.rest_ne (o : TwoPairs H a A b B) (f : ZMod 7 → k7)
    (hf : ∀ k, f k ≠ 0) (hs : ∑ k, f k = 0) (hi : ∑ k, (f k)⁻¹ = 0)
    (h1 : f a = f A) (h2 : f b = f B) (h3 : f b = -f a)
    (hx : x ∈ rest7 a A b B) (hy : y ∈ rest7 a A b B) (hne : x ≠ y) : f x^2 ≠ f y^2 := by
  have hsub : ({x,y} : Finset (ZMod 7)) ⊆ rest7 a A b B := by simp [insert_subset_iff,hx,hy]
  have hc : (rest7 a A b B \ {x,y}).card = 1 := by
    rw [card_sdiff_of_subset hsub,o.rest,card_eq_two.mpr ⟨x,y,hne,rfl⟩]
  obtain ⟨z,hz⟩ := card_eq_one.mp hc
  have hz' : z ∈ rest7 a A b B \ {x,y} := by rw [hz]; simp
  simp only [mem_sdiff,mem_insert,mem_singleton,not_or] at hz'
  have he (g : ZMod 7 → k7) (gs : ∑ i, g i = 0)
      (g1 : g a = g A) (g2 : g b = g B) (g3 : g b = -g a) :
      g x + g y + g z = 0 := by
    have hh := (sum_compl_add_sum (rest7 a A b B) g).trans gs
    have hrest : rest7 a A b B = insert z {x,y} := by rw [← sdiff_union_of_subset hsub,hz]; rfl
    obtain ⟨e₁,e₂,e₃,e₄⟩ := o.dist
    conv_lhs at hh => rhs; rw [hrest]
    rw [rest7,compl_compl,sum_insert (by simp [o.aa,e₁,e₂]),sum_insert (by simp [e₃,e₄]),
      sum_pair o.bb,sum_insert (by simp [hz'.2.1,hz'.2.2]),sum_pair hne] at hh
    linear_combination hh + g1 + g2 - 2*g3
  exact three_distinct_squares (hf x) (hf y) (hf z) (he f hs h1 h2 h3)
    (he _ hi (congrArg Inv.inv h1) (congrArg Inv.inv h2) (by rw [h3,inv_neg]))

private lemma Grid45.low_signs (g : Grid45 H a A b B c C r i I j J) :
    let f := code7 Hᵀ i I
    f a = f A ∧ f c = f C ∧ f c = -f a := g.ac.signs g.col.aa g.low

private lemma Grid45.low_middle (g : Grid45 H a A b B c C r i I j J) :
    code7 Hᵀ i I b ≠ code7 Hᵀ i I B := by
  obtain ⟨hs,hi⟩ := codes_sum g.col.mat g.col.aa g.col.row.symm
  obtain ⟨h1,h2,h3⟩ := g.low_signs
  exact fun h => g.ac.rest_ne _ (cnz7 g.col.mat i I) hs hi h1 h2 h3 (x:=b)
    (by rw [g.single]; simp) (y:=B) (by rw [g.single]; simp) g.ab.bb (congrArg (· ^ 2) h)

private lemma Grid45.squares (g : Grid45 H a A b B c C r i I j J)
    (hr : gap Hᵀ j i a < gap Hᵀ j i r)
    (hx : x ∈ rest7 i I j J) (hy : y ∈ rest7 i I j J) (hne : x ≠ y) :
    code7 H a A x ^ 2 ≠ code7 H a A y ^ 2 := by
  obtain ⟨hs,hi⟩ := codes_sum g.ab.mat g.ab.aa g.ab.row.symm
  obtain ⟨h1,h2,h3⟩ := g.col.toTwoPairs.signs g.ab.aa (g.low_col hr)
  exact g.col.toTwoPairs.rest_ne _ (cnz7 g.ab.mat a A) hs hi h1 h2 h3 hx hy hne



private lemma Grid45.extra (g : Grid45 H a A b B c C r i I j J) :
    ∃ x ∈ rest7 i I j J, x ∈ floorSet H b a := by
  obtain ⟨hi,hj,_⟩ := g.col.order g.ab g.first
  by_contra! hn
  have he : floorSet H b a = {i,I} := by
    apply Subset.antisymm _ (by simp [insert_subset_iff,hi,floor_same hi g.col.row.symm])
    intro t ht
    have hh : t ∉ rest7 i I j J := fun h => hn _ h ht
    simp only [rest7,mem_compl,not_not,mem_insert,mem_singleton] at hh
    rcases hh with rfl|rfl|rfl|rfl
    · simp
    · simp
    · exact (g.ab.floor_disj ht hj).elim
    · exact (g.ab.floor_disj (floor_same ht g.col.toTwoPairs.flip.row) hj).elim
  exact g.low_middle (g.ab.signs g.col.aa he).2.1

private lemma Grid45.short (g : Grid45 H a A b B c C r i I j J)
    (hx : x ∈ floorSet H b a) (hy : y ∉ floorSet H b a) (hz : z ∉ floorSet H b a)
    (he : rest7 i I j J = {x,y,z}) (hr : gap Hᵀ j i a < gap Hᵀ j i r) :
    code7 H a A i = code7 H a A x := by
  obtain ⟨hi,hj,_⟩ := g.col.order g.ab g.first
  have hx' : x ∈ rest7 i I j J := by rw [he]; simp
  simp only [rest7,mem_compl,mem_insert,mem_singleton,not_or] at hx'
  have hh : floorSet H b a = {i,I,x} := by
    apply Subset.antisymm _ (by simp [insert_subset_iff,hi,hx,floor_same hi g.col.row.symm])
    intro t ht
    by_cases h : t ∈ rest7 i I j J
    · rw [he,mem_insert,mem_insert,mem_singleton] at h
      simp only [mem_insert,mem_singleton]
      grind only
    simp only [rest7,mem_compl,not_not,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl
    · simp
    · simp
    · exact (g.ab.floor_disj ht hj).elim
    · exact (g.ab.floor_disj (floor_same ht g.col.toTwoPairs.flip.row) hj).elim
  have hs := g.col.toTwoPairs.signs g.ab.aa (g.low_col hr)
  exact g.ab.three_const g.col.aa (Ne.symm hx'.1) (Ne.symm hx'.2.1) hh hs.1

private lemma Grid45.hit (g : Grid45 H a A b B c C r i I j J)
    (hr : gap Hᵀ j i a < gap Hᵀ j i r) (hz : z ∈ rest7 i I j J) :
    gap H b a z = gap H b a i ∨ gap H b a z = gap H b a j := by
  obtain ⟨hi,hj,_⟩ := g.col.order g.ab g.first
  by_contra! hn
  have hz₁ : z ∉ floorSet H b a := fun h => hn.1 (le_antisymm (floor_mem.mp h i) (floor_mem.mp hi z))
  have hz₂ : z ∉ floorSet H a b := by
    intro h
    have h₁ := floor_mem.mp h j
    have h₂ := floor_mem.mp hj z
    apply hn.2; unfold gap at h₁ h₂ ⊢; linarith
  obtain ⟨x,hx,fx⟩ := g.extra
  obtain ⟨y,hy,fy⟩ := g.rev.extra
  rw [rest_flip] at hy
  rw [floor_neg] at fy
  have hxy : x ≠ y := fun e => g.ab.floor_disj fx (e.symm ▸ fy)
  have hxz : x ≠ z := fun e => hz₁ (e ▸ fx)
  have hyz : y ≠ z := fun e => hz₂ (e ▸ fy)
  have he : rest7 i I j J = {x,y,z} := by
    symm
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff,hx,hy,hz]
    rw [g.col.rest,card_eq_three.mpr ⟨x,y,z,hxy,hxz,hyz,rfl⟩]
  have h₁ := g.short fx (fun h => g.ab.floor_disj h fy) hz₁ he hr
  have h₂ := g.rev.short (x:=y) (y:=x) (z:=z) (by rw [floor_neg]; exact fy)
    (by rw [floor_neg]; exact fun h => g.ab.floor_disj fx h)
    (by rw [floor_neg]; exact hz₂) (by rw [rest_flip,he,insert_comm x y]) (by
      simp only [gap,wt_transpose,wt_neg] at hr ⊢; linarith)
  simp only [code7_neg,_root_.inv_inj] at h₂
  have h₃ := (g.col.toTwoPairs.signs g.ab.aa (g.low_col hr)).2.2
  apply g.squares hr hx hy hxy
  change code7 H a A j = -code7 H a A i at h₃
  rw [← h₁,← h₂,h₃,neg_sq]

private lemma Grid45.no_inner (g : Grid45 H a A b B c C r i I j J)
    (hr : gap Hᵀ j i a < gap Hᵀ j i r) (hr' : gap Hᵀ j i r < gap Hᵀ j i c) : False := by
  have hr₂ : gap (invertEntries H)ᵀ j i c < gap (invertEntries H)ᵀ j i r := by
    simp only [gap,wt_transpose,wt_neg] at hr' ⊢; linarith
  have hv (t) (ht : t ∈ rest7 i I j J) :
      (gap H b a t = gap H b a i ∧ gap H c b t = gap H c b j) ∨
      (gap H b a t = gap H b a j ∧ gap H c b t = gap H c b i) := by
    have e₁ := g.hit hr ht
    have e₂ := g.inv.hit hr₂ ht
    have e₃ := g.interior ht
    simp only [gap,wt_neg] at e₁ e₂ e₃ ⊢
    grind only
  obtain ⟨x,y,z,hxy,hxz,hyz,he⟩ := card_eq_three.mp g.col.rest
  have hx : x ∈ rest7 i I j J := by rw [he]; simp
  have hy : y ∈ rest7 i I j J := by rw [he]; simp
  have hz : z ∈ rest7 i I j J := by rw [he]; simp
  have eq (t l) (ht : t ∈ rest7 i I j J) (hl : l ∈ rest7 i I j J) (hne : t ≠ l)
      (he : gap H b a t = gap H b a l) : False := by
    have ht₁ := hv t ht
    have hl₁ := hv l hl
    have hne' : gap H b a i ≠ gap H b a j := by
      have hh := (g.col.order g.ab g.first).2.2
      simp only [gap,wt_transpose] at hh ⊢
      linarith
    exact g.different ht hne he (by grind only)
  have h1 := eq x y hx hy hxy
  have h2 := eq x z hx hz hxz
  have h3 := eq y z hy hz hyz
  have ex := hv x hx
  have ey := hv y hy
  have ez := hv z hz
  grind only



private lemma seven_collapse {u v z t : k7}
    (hu : u ≠ 0) (hv : v ≠ 0) (ht : t ≠ 0)
    (he : z*v = u^2) (hs : u+u+v+v+t+t+z=0)
    (hi : u⁻¹+u⁻¹+v⁻¹+v⁻¹+t⁻¹+t⁻¹+z⁻¹=0) : u = v ∧ t = u ∧ z = u := by
  have hz : z = u^2/v := (eq_div_iff hv).mpr he
  rw [hz] at hi
  have e : 2*u*v + 2*v^2 + 2*v*t + u^2 = 0 := by linear_combination v*hs - he
  have e' : 2*u*v*t+2*u^2*t+2*u^2*v+v^2*t = 0 := by
    field_simp at hi
    linear_combination hi
  have h7 : (7:k7) = 0 := by simpa only [Nat.cast_ofNat] using CharP.cast_eq_zero k7 7
  have eq : u = v := by
    apply sub_eq_zero.mp
    apply (pow_eq_zero_iff (by decide : 4 ≠ 0)).mp
    apply mul_left_cancel₀ ne_two_k7
    linear_combination (2*u*v+2*u^2+v^2)*e - 2*v*e' -
      (2*u^3*v-u^2*v^2+2*u*v^3)*h7
  subst v
  have ez : z = u := by rw [hz,sq,mul_div_cancel_right₀ _ hu]
  refine ⟨rfl,?_,ez⟩
  apply mul_left_cancel₀ ne_two_k7
  linear_combination hs - ez - u*h7

private lemma TwoPairs.sum_seven (o : TwoPairs H a A b B)
    (e : rest7 a A b B = {x,y,z}) (f : ZMod 7 → k7) (hs : ∑ i, f i = 0)
    (h₁ : f a = f A) (h₂ : f b = f B) (h₃ : f x = f y) :
    f a+f a+f b+f b+f x+f x+f z = 0 := by
  have hc := o.rest
  rw [e] at hc
  have hxy : x ≠ y := by
    intro he
    have hmm := card_insert_le y {z}
    rw [card_singleton] at hmm
    rw [he,insert_idem] at hc
    omega
  have hxz : x ≠ z := by
    intro he
    have hmm := card_insert_le y {z}
    rw [card_singleton] at hmm
    rw [he,insert_eq_of_mem (by simp : z ∈ ({y,z} : Finset _))] at hc
    omega
  have hyz : y ≠ z := by
    intro he
    rw [he,insert_eq_of_mem (mem_singleton_self z)] at hc
    have hmm := card_insert_le x {z}
    rw [card_singleton] at hmm
    omega
  have hh := (sum_compl_add_sum (rest7 a A b B) f).trans hs
  obtain ⟨e₁,e₂,e₃,e₄⟩ := o.dist
  conv_lhs at hh => rhs; rw [e]
  rw [rest7,compl_compl,sum_insert (by simp [o.aa,e₁,e₂]),sum_insert (by simp [e₃,e₄]),
    sum_pair o.bb,sum_insert (by simp [hxy,hxz]),sum_pair hyz] at hh
  linear_combination hh + h₁ + h₂ + h₃

private lemma TwoPairs.collapse (o : TwoPairs H a A b B)
    (e : rest7 a A b B = {x,y,z}) (f : ZMod 7 → k7)
    (hf : ∀ k, f k ≠ 0) (hs : ∑ k, f k = 0) (hi : ∑ k, (f k)⁻¹ = 0)
    (h₁ : f a = f A) (h₂ : f b = f B) (h₃ : f x = f y)
    (h₄ : f z * f b = f a^2) : ∀ k, f k = f a := by
  obtain ⟨h1,h2,h3⟩ := seven_collapse (hf _) (hf _) (hf _) h₄
    (o.sum_seven e f hs h₁ h₂ h₃) (o.sum_seven e _ hi
      (congrArg Inv.inv h₁) (congrArg Inv.inv h₂) (congrArg Inv.inv h₃))
  intro k
  have h : k ∈ rest7 a A b B ↔ k ∈ ({x,y,z} : Finset _) := by rw [e]
  simp only [rest7,mem_compl,mem_insert,mem_singleton] at h
  grind only

private structure Flat3 (H : Matrix (ZMod 7) (ZMod 7) ℂ) (a A b B p q r : ZMod 7) : Prop where
  base : TwoPairs H a A b B
  low : floorSet H b a = {p,q,r}
  pq : p ≠ q
  pr : p ≠ r
  qr : q ≠ r
  same : wt Hᵀ p = wt Hᵀ q
  eqA : code7 H a A p = code7 H a A q
  eqB : code7 H b B p = code7 H b B q
  up : goesUp H a A b B r p

private lemma Flat3.swap (f : Flat3 H a A b B p q r) : Flat3 H a A b B q p r := by
  have hc (i) : change7 H a i q r = change7 H a i p r := by
    have he (k) : wt H k p = wt H k q := congrFun f.same k
    simp only [change7,gap,he]
  exact ⟨f.base,by rw [f.low,insert_comm p q],f.pq.symm,f.qr,f.pr,f.same.symm,
    f.eqA.symm,f.eqB.symm,by simpa only [goesUp,hc] using f.up⟩

private lemma Flat3.rel (f : Flat3 H a A b B p q r) :
    code7 Hᵀ r p b / code7 Hᵀ r p a + code7 Hᵀ r q b / code7 Hᵀ r q a + 1 = 0 := by
  have he := low_sum7 f.base.mat b a f.base.dist.1.symm
  rw [f.low,sum_insert (by simp [f.pq,f.pr]),sum_pair f.qr] at he
  rw [cross_codes f.base.mat,cross_codes f.base.mat]
  field_simp [cnz7 f.base.mat]
  linear_combination he

private lemma Flat3.twice (f : Flat3 H a A b B p q r) :
    blockSum H a A b B r p = 2*code7 Hᵀ r p a + 2*code7 Hᵀ r p b := by
  have ha := f.base.three_const f.pq f.pr f.qr f.low f.eqA
  have hb := f.base.three_const' f.pq f.pr f.qr f.low f.eqB
  have eq (i j) (h : code7 H i j p = code7 H i j r) : code7 Hᵀ r p j = code7 Hᵀ r p i := by
    apply (div_eq_one_iff_eq (cnz7 f.base.mat.transpose _ _ _)).mp
    rw [cross_codes f.base.mat,h,div_self (cnz7 f.base.mat _ _ _)]
  change code7 Hᵀ r p a + code7 Hᵀ r p A + code7 Hᵀ r p b + code7 Hᵀ r p B = _
  rw [eq a A ha,eq b B hb]
  ring



private lemma Flat3.mem (f : Flat3 H a A b B p q r) :
    r ∈ floorSet H b a ∧ p ∈ floorSet H b a := by rw [f.low]; simp

private lemma Flat3.paused (f : Flat3 H a A b B p q r) (hz : z ∈ rest7 a A b B)
    (he : change7 H a z p r = 0)
    (hg : ∀ t ∈ rest7 a A b B, t ≠ z → 0 < change7 H a t p r) :
    code7 Hᵀ r p z / code7 Hᵀ r p a = 2 * (code7 Hᵀ r q b / code7 Hᵀ r q a) := by
  have hh := f.base.block_pause f.mem.1 f.mem.2 f.pr hz he hg
  rw [f.twice] at hh
  change 2*code7 Hᵀ r p a + 2*code7 Hᵀ r p b + code7 Hᵀ r p z = 0 at hh
  have he' := congrArg (· / code7 Hᵀ r p a) hh
  rw [add_div,add_div,mul_div_assoc,mul_div_assoc,div_self (cnz7 f.base.mat.transpose _ _ _),
    zero_div] at he'
  linear_combination he' - 2*f.rel

private lemma Flat3.pause (f : Flat3 H a A b B p q r) :
    ∃ x y z, rest7 a A b B = {x,y,z} ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      0 < change7 H a x p r ∧ change7 H a y p r = change7 H a x p r ∧
      change7 H a z p r = 0 := by
  have hn : ¬ strictRest H a A b B r p := by
    intro hh
    have he := f.base.block f.mem.1 f.mem.2 f.pr hh
    rw [f.twice] at he
    have he' := congrArg (· / code7 Hᵀ r p a) he
    have nz := cnz7 f.base.mat.transpose
    rw [add_div,mul_div_assoc,mul_div_assoc,div_self (nz _ _ _),zero_div] at he'
    apply mul_ne_zero ne_two_k7 (div_ne_zero (nz r q b) (nz r q a))
    linear_combination 2*f.rel - he'
  obtain ⟨z,hz,h₀,hg⟩ := f.base.pause f.mem.1 f.mem.2 f.up hn
  have hh := card_erase_of_mem hz
  rw [f.base.rest] at hh
  obtain ⟨x,y,hxy,e⟩ := card_eq_two.mp hh
  have hx := mem_erase.mp (show x ∈ (rest7 a A b B).erase z by rw [e]; simp)
  have hy := mem_erase.mp (show y ∈ (rest7 a A b B).erase z by rw [e]; simp)
  have hrest : rest7 a A b B = {x,y,z} := by
    rw [← insert_erase hz,e]
    ext t
    simp only [mem_insert,mem_singleton]
    tauto
  have ht := f.base.tie f.mem.1 f.mem.2 hrest
  have h₁ := hg x hx.2 hx.1
  have h₂ := hg y hy.2 hy.1
  exact ⟨x,y,z,hrest,hxy,hx.1,hy.1,h₁,by unfold tied at ht; grind only,h₀⟩

private lemma Flat3.prod (f : Flat3 H a A b B p q r)
    (hz : z ∈ rest7 a A b B) (he : change7 H a z p r = 0)
    (hg : ∀ t ∈ rest7 a A b B, t ≠ z → 0 < change7 H a t p r) :
    code7 Hᵀ p q z * code7 Hᵀ p q b = code7 Hᵀ p q a ^ 2 := by
  have hc (i) : change7 H a i q r = change7 H a i p r := by
    have eq (k) : wt H k p = wt H k q := congrFun f.same k
    simp only [change7,gap,eq]
  have e₁ := f.paused hz he hg
  have e₂ := f.swap.paused hz (by rw [hc,he]) (by simpa only [hc] using hg)
  have hn := cnz7 f.base.mat.transpose
  have eq (k) : code7 Hᵀ p q k = code7 Hᵀ r q k / code7 Hᵀ r p k := by
    unfold code7
    field_simp [lnz7 f.base.mat.transpose]
  rw [eq z,eq b,eq a]
  field_simp [hn] at e₁ e₂ ⊢
  linear_combination (code7 Hᵀ r q b * code7 Hᵀ r p a)*e₂ -
    (code7 Hᵀ r p b * code7 Hᵀ r q a)*e₁

private lemma Flat3.flat (f : Flat3 H a A b B p q r) :
    (∀ k, code7 Hᵀ p q k = code7 Hᵀ p q a) ∧
    ∃ x y, x ∈ rest7 a A b B ∧ y ∈ rest7 a A b B ∧ x ≠ y ∧
      0 < change7 H a x p r ∧ change7 H a y p r = change7 H a x p r := by
  obtain ⟨x,y,z,e,hxy,hxz,hyz,hx,hy,hz⟩ := f.pause
  have hc (i) : change7 H a i q r = change7 H a i p r := by
    have eq (k) : wt H k p = wt H k q := congrFun f.same k
    simp only [change7,gap,eq]
  have e₁ := f.base.peak f.mem.1 f.mem.2 e hxy hx hy hz
  have e₂ := f.base.peak f.mem.1 f.swap.mem.2 e hxy (by rwa [hc]) (by rw [hc,hc,hy]) (by rw [hc,hz])
  have e₃ : code7 H x y p = code7 H x y q := neg_injective (e₁.symm.trans e₂)
  have eq (i j) (h : code7 H i j p = code7 H i j q) : code7 Hᵀ p q i = code7 Hᵀ p q j := by
    symm
    apply (div_eq_one_iff_eq (cnz7 f.base.mat.transpose _ _ _)).mp
    rw [cross_codes f.base.mat,h,div_self (cnz7 f.base.mat _ _ _)]
  obtain ⟨hs,hi⟩ := codes_sum f.base.mat.transpose f.pq f.same
  refine ⟨f.base.collapse e _ (cnz7 f.base.mat.transpose p q) hs hi (eq _ _ f.eqA)
    (eq _ _ f.eqB) (eq x y e₃) (f.prod (by rw [e]; simp) hz ?_),x,y,
    by rw [e]; simp,by rw [e]; simp,hxy,hx,hy⟩
  intro t ht htz
  rw [e,mem_insert,mem_insert,mem_singleton] at ht
  grind only



private lemma Grid45.end_col (g : Grid45 H a A b B c C r i I j J)
    (hr : gap Hᵀ j i c = gap Hᵀ j i r) : floorSet Hᵀ i j = {c,C,r} := by
  obtain ⟨_,_,hab⟩ := g.col.order g.ab g.first
  obtain ⟨_,_,hbc⟩ := g.col.order g.bc g.last
  have hf : c ∈ floorSet Hᵀ i j := by
    apply floor_mem.mpr
    intro t
    rcases g.cover t with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [gap,wt_transpose,g.ab.row,g.bc.row,g.ac.flip.row] at hab hbc hr ⊢ <;> linarith
  have hfr : r ∈ floorSet Hᵀ i j := by
    apply floor_mem.mpr
    intro t
    have h := floor_mem.mp hf t
    simp only [gap] at h hr ⊢
    linarith
  apply Subset.antisymm _ (by simp [insert_subset_iff,hf,hfr,floor_same hf g.ac.flip.row.symm])
  intro t ht
  have h := floor_mem.mp ht c
  rcases g.cover t with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [gap,wt_transpose,g.ab.row,g.bc.row,g.ac.flip.row,mem_insert,mem_singleton] at h hab hbc hr ⊢ <;>
    first | tauto | linarith

private lemma Grid45.end_eq (g : Grid45 H a A b B c C r i I j J)
    (hr : gap Hᵀ j i c = gap Hᵀ j i r)
    (hf : ∀ k, code7 H c C k = code7 H c C j) (hx : x ∈ rest7 i I j J)
    (he : 0 < change7 Hᵀ j x c r) : gap H c b x = gap H c b i := by
  have hi := (g.col.order g.bc g.last).1
  apply le_antisymm _ (floor_mem.mp hi x)
  by_contra! hlt
  have hh := (g.interior hx).1
  have hc : 0 < change7 H a c x i := sub_pos.mpr hh
  have hC : change7 H a C x i = change7 H a c x i := by
    simp only [change7,gap,g.ac.flip.row]
  have hg (t) (ht : t ≠ c) (ht' : t ≠ C) :
      change7 H a t x i < change7 H a c x i := by
    rcases g.cover t with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [change7,gap,wt_transpose,g.ab.row,g.bc.row] at hr he hh hlt ⊢ <;>
      first | contradiction | linarith
  have hn := high_two g.ac.mat g.ac.bb hc hC hg
  rw [hf i,hf x] at hn
  apply mul_ne_zero ne_two_k7 (cnz7 g.ac.mat c C j)
  linear_combination hn

private lemma Grid45.end_strict (g : Grid45 H a A b B c C r i I j J)
    (hr : gap Hᵀ j i c = gap Hᵀ j i r)
    (hx : x ∈ rest7 i I j J) (hy : y ∈ rest7 i I j J) (hne : x ≠ y)
    (he : gap H c b x = gap H c b y) (hf : change7 Hᵀ j y c r = change7 Hᵀ j x c r)
    (hl : gap H b a x < gap H b a y) : False := by
  have hab := (g.col.order g.ab g.first).2.2
  have hbc := (g.col.order g.bc g.last).2.2
  have ho := g.ab.isolate (show 0 < change7 H a b y x from sub_pos.mpr hl) (by
    intro t ht
    simp only [rest7,mem_compl,mem_insert,mem_singleton] at ht
    rcases g.cover t with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [change7,gap,wt_transpose,g.ac.flip.row] at he hf hl ⊢ <;>
      first | tauto | linarith)
  apply g.squares (by linarith) hx hy hne
  rw [ho,neg_sq]

private lemma Grid45.end_up (g : Grid45 H a A b B c C r i I j J)
    (hr : gap Hᵀ j i c = gap Hᵀ j i r) (hg : goesUp Hᵀ j J i I r c) : False := by
  have ha : code7 Hᵀ j J c = code7 Hᵀ j J C := (g.ac.flip.signs g.col.bb g.high).1
  have hb : code7 Hᵀ i I c = code7 Hᵀ i I C := g.low_signs.2.1
  have f : Flat3 Hᵀ j J i I c C r := ⟨g.col.toTwoPairs.flip,g.end_col hr,g.ac.bb,
    g.apart.2.2.2.2.1.symm,g.apart.2.2.2.2.2.symm,g.ac.flip.row.symm,ha,hb,hg⟩
  obtain ⟨hf,x,y,hx,hy,hxy,he,hf'⟩ := f.flat
  rw [rest_flip] at hx hy
  have h₁ := g.end_eq hr hf hx he
  have h₂ := g.end_eq hr hf hy (hf'.symm ▸ he)
  have e := h₁.trans h₂.symm
  rcases lt_trichotomy (gap H b a x) (gap H b a y) with hh|hh|hh
  · exact g.end_strict hr hx hy hxy e hf' hh
  · exact g.different hx hxy hh e
  · exact g.end_strict hr hy hx hxy.symm e.symm hf'.symm hh

private lemma Grid45.endpoint (g : Grid45 H a A b B c C r i I j J)
    (hr : gap Hᵀ j i c = gap Hᵀ j i r) : False := by
  let o := g.col.toTwoPairs.flip
  have hc : c ∈ floorSet Hᵀ i j := by rw [g.end_col hr]; simp
  have hr' : r ∈ floorSet Hᵀ i j := by rw [g.end_col hr]; simp
  have hne : wt H c ≠ wt H r := by
    intro he
    have hh : r ∈ layer H c := (mem_layer _ _).mpr he.symm
    rw [g.ac.two,mem_insert,mem_singleton] at hh
    have := g.apart
    grind only
  rcases le_total (∑ k ∈ rest7 j J i I, gap Hᵀ k j r)
    (∑ k ∈ rest7 j J i I, gap Hᵀ k j c) with hh|hh
  · exact g.end_up hr (o.rise hr' hc hne.symm hh)
  · exact g.rev.end_up (by simp only [gap,wt_transpose,wt_neg] at hr ⊢; linarith)
      (up_inv hc hr' (o.rise hc hr' hne hh))

private lemma Grid45.false (g : Grid45 H a A b B c C r i I j J) : False := by
  rcases g.bound.eq_or_lt with h|h
  · apply g.inv.endpoint
    simp only [gap,wt_transpose,wt_neg] at h ⊢
    linarith
  have hb := g.inv.bound
  have h' : gap Hᵀ j i r ≤ gap Hᵀ j i c := by
    simp only [gap,wt_transpose,wt_neg] at hb ⊢
    linarith
  rcases h'.eq_or_lt with he|he
  · exact g.endpoint he.symm
  exact g.no_inner h he

private lemma no_four_five (h : CHad H) (hr : ∀ a, (layer H a).card ≤ 2)
    (hc : ∀ a, (layer Hᵀ a).card ≤ 2) (hr4 : countLayers H = 4)
    (hc5 : countLayers Hᵀ = 5) : False := by
  obtain ⟨i,I,j,J,v⟩ := pairs_five h.transpose hc hc5
  obtain ⟨a,A,b,B,c,C,r,g⟩ := grid_of_four h hr hr4 v
  exact g.false


private lemma pair_six (h : CHad H) (h₂ : ∀ a, (layer H a).card ≤ 2)
    (hc : countLayers H = 6) : ∃ i I, i ≠ I ∧ layer H i = {i,I} ∧
      ∀ x ∉ layer H i, ∀ y, wt H x = wt H y → x = y := by
  classical
  have hdup : ∃ a A, a ≠ A ∧ wt H a = wt H A := by
    by_contra! hn
    have hi : Function.Injective (wt H) := fun i j he =>
      Classical.byContradiction (fun hne => hn i j hne he)
    rw [countLayers,card_image_of_injective _ hi,card_univ,ZMod.card] at hc
    omega
  obtain ⟨a,A,ha,ea⟩ := hdup
  have eq {i j} (hij : i ≠ j) (he : wt H i = wt H j) : layer H i = {i,j} := by
    symm
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff,mem_layer,he]
    rw [card_eq_two.mpr ⟨i,j,hij,rfl⟩]
    exact h₂ _

  refine ⟨a,A,ha,eq ha ea,?_⟩
  intro x hx y he
  by_contra hn
  have w : TwoPairs H a A x y :=
    ⟨h,eq ha ea,eq hn he,ha,hn,fun he => hx ((mem_layer _ _).mpr he.symm)⟩
  rw [w.rest_image] at hc
  have hh := (card_image_le (s:=rest7 a A x y) (f:=wt H)).trans_eq w.rest
  omega

private lemma TwoPairs.wide (o : TwoPairs H a A b B)
    (hi : ∀ x ∉ layer Hᵀ i, ∀ y, wt Hᵀ x = wt Hᵀ y → x = y) :
    ∃ D ⊆ (layer Hᵀ i)ᶜ, 4 ≤ D.card ∧ ∀ x ∈ D, ∀ y ∈ D, gap H b a x = gap H b a y := by
  have hit {a A b B} (u : TwoPairs H a A b B) (hn : i ∉ floorSet H b a) :
      floorSet H b a ⊆ (layer Hᵀ i)ᶜ ∧ 4 ≤ (floorSet H b a).card := by
    have hs : floorSet H b a ⊆ (layer Hᵀ i)ᶜ := by
      intro x hx
      exact mem_compl.mpr fun he => hn (floor_same hx ((mem_layer _ _).mp he))
    refine ⟨hs,?_⟩
    by_contra! h
    obtain ⟨x,hx,y,_,hne,he⟩ := u.contains_pair (by omega)
    exact hne (hi x (mem_compl.mp (hs hx)) y he)
  by_cases ha : i ∈ floorSet H b a
  · obtain ⟨hs,hh⟩ := hit o.flip (fun he => o.floor_disj ha he)
    refine ⟨_,hs,hh,?_⟩
    intro x hx y hy
    have ht := level_delta hx hy
    simp only [change7,gap] at ht ⊢
    linarith
  obtain ⟨hs,hh⟩ := hit o ha
  exact ⟨_,hs,hh,fun x hx y hy => le_antisymm (floor_mem.mp hx y) (floor_mem.mp hy x)⟩

private lemma no_four_six (h : CHad H) (hr : ∀ a, (layer H a).card ≤ 2)
    (hc : ∀ a, (layer Hᵀ a).card ≤ 2) (hr4 : countLayers H = 4)
    (hc6 : countLayers Hᵀ = 6) : False := by
  obtain ⟨i,I,hi,he,hs⟩ := pair_six h.transpose hc hc6
  obtain ⟨a,A,b,B,c,C,r,ab,bc,ac,er,_,_⟩ := three_pairs_of_four h hr hr4 (fun _ => 0)
  obtain ⟨D,hD,hD',eD⟩ := ab.wide hs
  obtain ⟨F,hF,hF',eF⟩ := bc.wide hs
  have hh := card_le_card (union_subset hD hF)
  rw [card_compl,he,card_eq_two.mpr ⟨i,I,hi,rfl⟩,ZMod.card] at hh
  have heq := card_union_add_card_inter D F
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (show 1 < (D ∩ F).card by omega)
  obtain ⟨h₁,h₂⟩ := mem_inter.mp hx
  obtain ⟨h₃,h₄⟩ := mem_inter.mp hy
  exact hxy (hs _ (mem_compl.mp (hD h₁)) _
    (three_pairs_constant ab bc ac er (eD x h₁ y h₃) (eF x h₂ y h₄)))



private lemma rest_ne3 (o : TwoPairs H a A b B) (e : rest7 a A b B = {x,y,z}) :
    x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  have hc := o.rest
  rw [e] at hc
  have hz : ({y,z} : Finset (ZMod 7)).card ≤ 2 := by
    have hh := card_insert_le y {z}
    rwa [card_singleton] at hh
  have hx : x ∉ ({y,z} : Finset _) := by
    intro h
    rw [insert_eq_of_mem h] at hc
    omega
  rw [card_insert_of_notMem hx] at hc
  simp only [mem_insert,mem_singleton,not_or] at hx
  exact ⟨hx.1,hx.2,by rintro rfl; simp at hc⟩

private def straight7 (H : Matrix (ZMod 7) (ZMod 7) ℂ) (a A b B p q : ZMod 7) :=
  ∀ x ∈ rest7 a A b B, ∀ y ∈ rest7 a A b B, change7 H a x q p = change7 H a y q p

private def fork7 (H : Matrix (ZMod 7) (ZMod 7) ℂ) (a x y z p q : ZMod 7) :=
  change7 H a y q p = change7 H a x q p ∧ change7 H a z q p < change7 H a x q p

private lemma TwoPairs.fork (o : TwoPairs H a A b B)
    (hp : p ∈ floorSet H b a) (hq : q ∈ floorSet H b a) (hg : goesUp H a A b B p q)
    (hn : ¬ straight7 H a A b B p q) :
    ∃ x y z, rest7 a A b B = {x,y,z} ∧ fork7 H a x y z p q := by
  obtain ⟨x,y,z,_,_,_,e⟩ := card_eq_three.mp o.rest
  have h₁ := hg.1 x (by rw [e]; simp)
  have h₂ := hg.1 y (by rw [e]; simp)
  have h₃ := hg.1 z (by rw [e]; simp)
  have ht := o.tie hp hq e
  have hne : ¬ (change7 H a x q p = change7 H a y q p ∧ change7 H a x q p = change7 H a z q p) := by
    intro h
    apply hn
    simp only [straight7,e,mem_insert,mem_singleton]
    grind only
  have hu : fork7 H a x y z p q ∨ fork7 H a x z y p q ∨ fork7 H a y z x p q := by
    unfold tied at ht
    unfold fork7
    grind only
  rcases hu with h|h|h
  · exact ⟨x,y,z,e,h⟩
  · exact ⟨x,z,y,by rw [e,pair_comm y z],h⟩
  · refine ⟨y,z,x,?_,h⟩
    rw [e]; ext i; simp only [mem_insert,mem_singleton]; tauto

private lemma TwoPairs.fork_sign (o : TwoPairs H a A b B)
    (hp : p ∈ floorSet H b a) (hq : q ∈ floorSet H b a) (hg : goesUp H a A b B p q)
    (e : rest7 a A b B = {x,y,z}) (h : fork7 H a x y z p q) :
    code7 H x y p = -code7 H x y q := by
  have ht := lt_of_le_of_lt (hg.1 z (by rw [e]; simp)) h.2
  apply high_two o.mat (rest_ne3 o e).1 ht h.1
  intro k hk hk'
  by_cases h₀ : k ∈ rest7 a A b B
  · rw [e,mem_insert,mem_insert,mem_singleton] at h₀
    exact ((h₀.resolve_left hk).resolve_left hk') ▸ h.2
  simp only [rest7,mem_compl,not_not,mem_insert,mem_singleton] at h₀
  rcases h₀ with rfl|rfl|rfl|rfl
  · simpa only [change7,gap,sub_self] using ht
  · simpa only [change7,gap,o.row,sub_self] using ht
  · exact (level_delta hp hq).trans_lt ht
  · simpa only [change7,gap,o.flip.row] using (level_delta hp hq).trans_lt ht

private lemma ch_add (H : Matrix (ZMod 7) (ZMod 7) ℂ) (a i p q r : ZMod 7) :
    change7 H a i r p = change7 H a i q p + change7 H a i r q := by unfold change7; ring

private lemma up_trans (hg : goesUp H a A b B p q) (hh : goesUp H a A b B q r) :
    goesUp H a A b B p r := by
  obtain ⟨i,hi,he⟩ := hg.2
  exact ⟨fun j hj => by rw [ch_add H a j p q r]; exact add_nonneg (hg.1 j hj) (hh.1 j hj),
    i,hi,by rw [ch_add H a i p q r]; exact add_pos_of_pos_of_nonneg he (hh.1 i hi)⟩

private lemma straight_add (hg : straight7 H a A b B p q) (hh : straight7 H a A b B q r) :
    straight7 H a A b B p r := by
  intro i hi j hj
  rw [ch_add H a i p q r,ch_add H a j p q r,hg i hi j hj,hh i hi j hj]

private lemma TwoPairs.fork_next (o : TwoPairs H a A b B) (hp : p ∈ floorSet H b a)
    (hq : q ∈ floorSet H b a) (hr : r ∈ floorSet H b a)
    (g : goesUp H a A b B p q) (h : goesUp H a A b B q r)
    (e : rest7 a A b B = {x,y,z}) (hf : fork7 H a x y z p q) :
    straight7 H a A b B q r ∧ fork7 H a x y z p r := by
  have ht := o.tie hq hr e
  have hu := o.tie hp hr e
  have h₀ := g.1 z (by rw [e]; simp)
  have h₁ := h.1 x (by rw [e]; simp)
  have h₂ := h.1 y (by rw [e]; simp)
  have h₃ := h.1 z (by rw [e]; simp)
  have eq : change7 H a x r q = change7 H a y r q ∧ change7 H a x r q = change7 H a z r q := by
    by_contra hn
    have hl : fork7 H a x y z q r ∧ fork7 H a x y z p r := by
      simp only [fork7,tied,ch_add H a _ p q r] at ht hu hf ⊢
      grind only
    have e₁ := o.fork_sign hp hq g e hf
    have e₂ := o.fork_sign hq hr h e hl.1
    have e₃ := o.fork_sign hp hr (up_trans g h) e hl.2
    apply mul_ne_zero ne_two_k7 (cnz7 o.mat x y p)
    linear_combination e₁ - e₂ + e₃
  constructor
  · simp only [straight7,e,mem_insert,mem_singleton]
    grind only
  · simp only [fork7,ch_add H a _ p q r] at hf ⊢
    grind only



private lemma TwoPairs.straight_sum (o : TwoPairs H a A b B)
    (hp : p ∈ floorSet H b a) (hq : q ∈ floorSet H b a) (hg : goesUp H a A b B p q)
    (hs : straight7 H a A b B p q) :
    ∑ i ∈ rest7 a A b B, lc7 H i p / lc7 H i q = 0 := by
  obtain ⟨x,hx,hh⟩ := hg.2
  have hn : p ≠ q := by rintro rfl; simp [change7] at hh
  apply column_min o.mat hn x _ hx
  · intro i hi
    have ht := hs i hi x hx
    unfold change7 gap at ht ⊢
    linarith
  intro i hi
  have he : change7 H a i q p = 0 := by
    simp only [rest7,mem_compl,not_not,mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · simp [change7,gap]
    · simp [change7,gap,o.row]
    · exact level_delta hp hq
    · simpa only [change7,gap,o.flip.row] using level_delta hp hq
  unfold change7 gap at hh he ⊢
  linarith

private lemma TwoPairs.straight_ratio (o : TwoPairs H a A b B)
    (hp : p ∈ floorSet H b a) (hq : q ∈ floorSet H b a) (hg : goesUp H a A b B p q)
    (hs : straight7 H a A b B p q) (e : rest7 a A b B = {x,y,z})
    (hx : code7 H x y p = code7 H x y q) :
    code7 H x z p = -2*code7 H x z q := by
  obtain ⟨h1,h2,h3⟩ := rest_ne3 o e
  have hh := o.straight_sum hp hq hg hs
  rw [e,sum_insert (by simp [h1,h2]),sum_pair h3] at hh
  have he := congrArg (· / code7 Hᵀ q p x) hh
  change (code7 Hᵀ q p x + (code7 Hᵀ q p y + code7 Hᵀ q p z)) / _ = _ at he
  rw [add_div,add_div,div_self (cnz7 o.mat.transpose _ _ _),cross_codes o.mat,
    cross_codes o.mat,hx,div_self (cnz7 o.mat _ _ _),zero_div] at he
  field_simp [cnz7 o.mat] at he
  linear_combination he

private lemma TwoPairs.first_straight (o : TwoPairs H a A b B)
    (hp : p ∈ floorSet H b a) (hq : q ∈ floorSet H b a)
    (hu : u ∈ floorSet H b a) (hv : v ∈ floorSet H b a)
    (g : goesUp H a A b B p q) (h : goesUp H a A b B q u)
    (k : goesUp H a A b B u v) : straight7 H a A b B p q := by
  by_contra hn
  obtain ⟨x,y,z,e,hf⟩ := o.fork hp hq g hn
  obtain ⟨su,fu⟩ := o.fork_next hp hq hu g h e hf
  obtain ⟨sv,fv⟩ := o.fork_next hp hu hv (up_trans g h) k e fu
  have e₁ := o.fork_sign hp hq g e hf
  have e₂ := o.fork_sign hp hu (up_trans g h) e fu
  have e₃ := o.fork_sign hp hv (up_trans (up_trans g h) k) e fv
  have eq := neg_injective (e₁.symm.trans e₂)
  have ev := neg_injective (e₂.symm.trans e₃)
  have h₁ := o.straight_ratio hq hu h su e eq
  have h₂ := o.straight_ratio hu hv k sv e ev
  have h₃ := o.straight_ratio hq hv (up_trans h k) (straight_add su sv) e (eq.trans ev)
  apply mul_ne_zero (mul_ne_zero ne_two_k7 ne_three_k7) (cnz7 o.mat x z v)
  linear_combination -h₁ + 2*h₂ + h₃



private lemma TwoPairs.last_straight (o : TwoPairs H a A b B)
    (hp : p ∈ floorSet H b a) (hq : q ∈ floorSet H b a)
    (hu : u ∈ floorSet H b a) (hv : v ∈ floorSet H b a)
    (g : goesUp H a A b B p q) (h : goesUp H a A b B q u)
    (k : goesUp H a A b B u v) : straight7 H a A b B u v := by
  have hh := o.flip.inv.first_straight (p:=v) (q:=u) (u:=q) (v:=p)
    (by rw [floor_neg]; exact hv) (by rw [floor_neg]; exact hu)
    (by rw [floor_neg]; exact hq) (by rw [floor_neg]; exact hp)
    (up_inv hu hv k) (up_inv hq hu h) (up_inv hp hq g)
  intro x hx y hy
  have he := hh x (by rw [rest_flip]; exact hx) y (by rw [rest_flip]; exact hy)
  simp only [change7,gap,wt_neg] at he ⊢
  linarith

private lemma no_run4 (o : TwoPairs H a A b B) (w : Fin 4 → ZMod 7)
    (he : ∀ i j, i < j → (∑ k ∈ rest7 a A b B, lc7 H k (w i) / lc7 H k (w j)) = 0) : False := by
  let D := rest7 a A b B
  let U : Matrix (Fin 4) ↥D k7 := Matrix.of (fun i k => (lc7 H k (w i))⁻¹)
  let V : Matrix ↥D (Fin 4) k7 := Matrix.of (fun k i => lc7 H k (w i))
  have eq (i j) : (U*V) i j = ∑ k ∈ D, lc7 H k (w j)/lc7 H k (w i) := by
    rw [Matrix.mul_apply]
    simp only [U,V,of_apply,div_eq_mul_inv,mul_comm (lc7 H _ (w j))]
    exact (sum_subtype D (p:=fun k => k ∈ D) (fun _ => Iff.rfl)
      (fun k => (lc7 H k (w i))⁻¹ * lc7 H k (w j))).symm
  have hu : (U*V).IsUpperTriangular := by
    intro i j hij
    rw [eq]
    exact he j i hij
  have hdiag (i) : (U*V) i i = 3 := by
    rw [eq]
    simp only [D,div_self (lnz7 o.mat _ _),sum_const,o.rest,nsmul_eq_mul,mul_one,Nat.cast_ofNat]
  have hdet : (U*V).det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular hu]
    exact prod_ne_zero_iff.mpr fun i _ => by rw [hdiag]; exact ne_three_k7
  have hm := Matrix.rank_mul_le U V
  rw [Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)),
    Fintype.card_fin] at hm
  have ht := (hm.trans (min_le_left _ _)).trans U.rank_le_card_width
  rw [Fintype.card_coe,o.rest] at ht
  omega

private lemma TwoPairs.middle_fork (o : TwoPairs H a A b B)
    (hp : p ∈ floorSet H b a) (hq : q ∈ floorSet H b a)
    (hu : u ∈ floorSet H b a) (hv : v ∈ floorSet H b a)
    (g : goesUp H a A b B p q) (h : goesUp H a A b B q u)
    (k : goesUp H a A b B u v) :
    ∃ x y z, rest7 a A b B = {x,y,z} ∧ fork7 H a x y z q u := by
  apply o.fork hq hu h
  intro su
  have sq := o.first_straight hp hq hu hv g h k
  have sv := o.last_straight hp hq hu hv g h k
  have h01 := o.straight_sum hp hq g sq
  have h02 := o.straight_sum hp hu (up_trans g h) (straight_add sq su)
  have h03 := o.straight_sum hp hv (up_trans g (up_trans h k)) (straight_add sq (straight_add su sv))
  have h12 := o.straight_sum hq hu h su
  have h13 := o.straight_sum hq hv (up_trans h k) (straight_add su sv)
  have h23 := o.straight_sum hu hv k sv
  apply no_run4 o ![p,q,u,v]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> assumption



private structure SevenSlots (H : Matrix (ZMod 7) (ZMod 7) ℂ) (p q u v i I r : ZMod 7) : Prop where
  mat : CHad H
  cover : ∀ t, t = p ∨ t = q ∨ t = u ∨ t = v ∨ t = i ∨ t = I ∨ t = r
  pq : p ≠ q
  uv : u ≠ v
  ii : i ≠ I
  rp : r ≠ p
  rq : r ≠ q
  ru : r ≠ u
  rv : r ≠ v
  ri : r ≠ i
  rI : r ≠ I
  same : wt Hᵀ i = wt Hᵀ I

private lemma SevenSlots.gap_eq (d : SevenSlots H p q u v i I r) (x y) :
    gap H x y i = gap H x y I := by
  have hh (x) : wt H x i = wt H x I := congrFun d.same x
  simp only [gap,hh]

private lemma SevenSlots.between (d : SevenSlots H p q u v i I r)
    (x y) {m' : ℝ} (h : ∀ t, t ≠ r → gap H x y t ≤ m') :
    gap H x y r ≤ m' := by
  obtain ⟨t,ht,he⟩ := wt_extreme d.mat.transpose 0 r x y
  have hh := h t ht
  simp only [gap,wt_transpose] at hh he ⊢
  linarith

private lemma only_two_anti (h : CHad H) (hxy : x ≠ y) (hpq : p ≠ q)
    (he : gap H x y p = gap H x y q)
    (hl : ∀ t, t ≠ p → t ≠ q → gap H x y p < gap H x y t) :
    code7 H x y p = -code7 H x y q := by
  have hm : floorSet H x y = {p,q} := by
    ext t
    rw [floor_mem,mem_insert,mem_singleton]
    have hmin (l) : gap H x y p ≤ gap H x y l := by
      by_cases h₁ : l = p
      · exact h₁ ▸ le_rfl
      by_cases h₂ : l = q
      · rw [h₂,he]
      exact (hl l h₁ h₂).le
    constructor
    · intro ht
      by_contra! hn
      exact (hl t hn.1 hn.2).not_ge (ht p)
    · rintro (rfl|rfl)
      · exact hmin
      · rw [← he]; exact hmin
  have hx := low_sum7 h x y hxy
  rw [hm,sum_pair hpq] at hx
  have hn (t) : code7 H y x t = (code7 H x y t)⁻¹ := by rw [code7,code7,inv_div]
  rw [hn,hn] at hx
  apply inv_injective
  rw [inv_neg]
  exact eq_neg_of_add_eq_zero_left hx

private lemma only_two_anti' (h : CHad H) (hxy : x ≠ y) (hpq : p ≠ q)
    (he : gap H x y p = gap H x y q)
    (hl : ∀ t, t ≠ p → t ≠ q → gap H x y t < gap H x y p) :
    code7 H x y p = -code7 H x y q := by
  have hh := only_two_anti (chad_invert h) hxy hpq
    (by simp only [gap,wt_neg] at he ⊢; linarith) (by
      intro t ht ht'
      have := hl t ht ht'
      simp only [gap,wt_neg] at this ⊢
      linarith)
  rw [code7_neg,code7_neg,← inv_neg] at hh
  exact inv_injective hh

private def bracket7 (s t c r : ℝ) := (r = s ∧ t ≤ c) ∨ (r = t ∧ c ≤ s)

private lemma SevenSlots.bracket (d : SevenSlots H p q u v i I r) (hxy : x ≠ y)
    (e₁ : gap H x y p = gap H x y q) (e₂ : gap H x y u = gap H x y v)
    (h : gap H x y p < gap H x y u)
    (h₁ : code7 H x y p ≠ -code7 H x y q) (h₂ : code7 H x y u ≠ -code7 H x y v) :
    bracket7 (gap H x y p) (gap H x y u) (gap H x y i) (gap H x y r) := by
  have ei := d.gap_eq x y
  have el : gap H x y i ≤ gap H x y p ∨ gap H x y r ≤ gap H x y p := by
    by_contra! hx
    apply h₁ (only_two_anti d.mat hxy d.pq e₁ _)
    intro t ht ht'
    have := d.cover t
    grind only
  have eh : gap H x y u ≤ gap H x y i ∨ gap H x y u ≤ gap H x y r := by
    by_contra! hx
    apply h₂ (only_two_anti' d.mat hxy d.uv e₂ _)
    intro t ht ht'
    have := d.cover t
    grind only
  have hmin : gap H x y p ≤ gap H x y r ∨ gap H x y i ≤ gap H x y r := by
    by_contra! hh
    obtain ⟨k,hk,hk'⟩ := wt_extreme d.mat.transpose 0 r y x
    have hlt : gap H x y r < gap H x y k := by have := d.cover k; grind only
    simp only [gap,wt_transpose] at hk' hlt
    linarith
  have hmax : gap H x y r ≤ gap H x y u ∨ gap H x y r ≤ gap H x y i := by
    by_contra! hh
    obtain ⟨k,hk,hk'⟩ := wt_extreme d.mat.transpose 0 r x y
    have hlt : gap H x y k < gap H x y r := by have := d.cover k; grind only
    simp only [gap,wt_transpose] at hk' hlt
    linarith
  unfold bracket7
  grind only



private lemma SevenSlots.out (d : SevenSlots H p q u v i I r)
    (hxy : wt H x ≠ wt H y)
    (hx : bracket7 (gap H x z p) (gap H x z u) (gap H x z i) (gap H x z r))
    (hy : bracket7 (gap H y z p) (gap H y z u) (gap H y z i) (gap H y z r))
    (hlt : gap H x z p < gap H x z u)
    (h1 : gap H x y p = gap H x y q)
    (h2 : gap H x y p = gap H x y u)
    (h3 : gap H x y p = gap H x y v) :
    code7 H x y i = -code7 H x y I ∧
    gap H x z i ≠ gap H x z r ∧ gap H y z i ≠ gap H y z r ∧ gap H x y i ≠ gap H x y r := by
  have ei := d.gap_eq x y
  have hl : gap H x y r ≤ gap H x y p ∨ gap H x y r ≤ gap H x y i := by
    have hh : gap H x y r ≤ max (gap H x y p) (gap H x y i) := by
      apply d.between
      intro t ht
      have := d.cover t
      grind only [le_max_left,le_max_right]
    exact le_max_iff.mp hh
  have hu : gap H x y p ≤ gap H x y r ∨ gap H x y i ≤ gap H x y r := by
    have hh : gap H y x r ≤ max (gap H y x p) (gap H y x i) := by
      have ea (l m) (h : gap H x y l = gap H x y m) : gap H y x l = gap H y x m := by
        unfold gap at h ⊢; linarith
      have ec := ea _ _ ei
      have e₁ := ea _ _ h1
      have e₂ := ea _ _ h2
      have e₃ := ea _ _ h3
      apply d.between
      intro t ht
      have := d.cover t
      grind only [le_max_left,le_max_right]
    have hv := le_max_iff.mp hh
    unfold gap at hv ⊢
    grind only
  have he (l) : gap H x y l = gap H x z l - gap H y z l := by unfold gap; ring
  have hm : gap H x y r = gap H x y p ∧ gap H x z i ≠ gap H x z r ∧ gap H y z i ≠ gap H y z r := by
    have := he r
    have := he p
    have := he u
    have := he i
    unfold bracket7 at hx hy
    grind only
  have hn : gap H x y i ≠ gap H x y p := by
    intro h
    obtain ⟨t,ht⟩ := diff_nonconstant d.mat hxy.symm (gap H x y p)
    have hh : gap H x y t = gap H x y p := by have := d.cover t; grind only
    exact ht hh
  have hh (t) (ht : t ≠ i) (hI : t ≠ I) : gap H x y t = gap H x y p := by
    have := d.cover t
    grind only
  refine ⟨?_,hm.2.1,hm.2.2,by rw [hm.1]; exact hn⟩
  have hne : x ≠ y := fun e => hxy (by rw [e])
  rcases hn.lt_or_gt with lt|gt
  · exact only_two_anti d.mat hne d.ii ei fun t ht hI => lt.trans_eq (hh t ht hI).symm
  · exact only_two_anti' d.mat hne d.ii ei fun t ht hI => (hh t ht hI).trans_lt gt

private lemma SevenSlots.bad (d : SevenSlots H p q u v i I r) (o : TwoPairs H a A b B)
    (hp : p ∈ floorSet H b a) (hq : q ∈ floorSet H b a)
    (hu : u ∈ floorSet H b a) (hv : v ∈ floorSet H b a)
    (e : rest7 a A b B = {x,y,z})
    (hn : code7 H x y i = -code7 H x y I ∧
      gap H x z i ≠ gap H x z r ∧ gap H y z i ≠ gap H y z r ∧ gap H x y i ≠ gap H x y r) : False := by
  have hs : floorSet H a b ⊆ ({i,I,r} : Finset _) := by
    intro t ht
    simp only [mem_insert,mem_singleton]
    rcases d.cover t with h|h|h|h|h
    · exact (o.floor_disj (h.symm ▸ hp) ht).elim
    · exact (o.floor_disj (h.symm ▸ hq) ht).elim
    · exact (o.floor_disj (h.symm ▸ hu) ht).elim
    · exact (o.floor_disj (h.symm ▸ hv) ht).elim
    exact h
  have hi : i ∈ floorSet H a b := by
    by_contra hn
    have hh : floorSet H a b ⊆ {r} := by
      intro t ht
      have hm := hs ht
      simp only [mem_insert,mem_singleton] at hm ⊢
      rcases hm with h|h|h
      · exact (hn (h ▸ ht)).elim
      · exact (hn (floor_same ht (h.symm ▸ d.same.symm))).elim
      exact h
    have hc := (floor_bound o.mat a b).trans (card_le_card hh)
    simp at hc
  have hr : r ∉ floorSet H a b := by
    intro hr
    have ht := o.flip.tie hi hr (rest_flip.trans e)
    have hh (l m) (he : gap H l m i ≠ gap H l m r) :
        change7 H b l r i ≠ change7 H b m r i := by
      intro h
      apply he
      unfold change7 gap at h
      unfold gap; linarith
    have e₁ := hh x z hn.2.1
    have e₂ := hh y z hn.2.2.1
    have e₃ := hh x y hn.2.2.2
    unfold tied at ht
    grind only
  have he : floorSet H a b = {i,I} := by
    apply Subset.antisymm _ (by simp [insert_subset_iff,hi,floor_same hi d.same])
    intro t ht
    have hm := hs ht
    simp only [mem_insert,mem_singleton] at hm ⊢
    grind only
  obtain ⟨e₁,e₂,e₃⟩ := o.flip.signs d.ii he
  obtain ⟨s₁,s₂⟩ := codes_sum o.mat.transpose d.ii d.same
  have hxy := (rest_ne3 o e).1
  apply o.flip.rest_ne _ (cnz7 o.mat.transpose i I) s₁ s₂ e₁ e₂ e₃
    (x:=x) (by rw [rest_flip,e]; simp) (y:=y) (by rw [rest_flip,e]; simp) hxy
  have hx : code7 Hᵀ i I y = -code7 Hᵀ i I x := by
    have hh := cross_codes o.mat x y i I
    rw [div_eq_iff (cnz7 o.mat.transpose _ _ _),hn.1,div_neg,div_self (cnz7 o.mat _ _ _)] at hh
    simpa using hh
  rw [hx,neg_sq]



private lemma SevenSlots.impossible (d : SevenSlots H p q u v i I r) (w : Pairs5 H a A b B)
    (hp : p ∈ floorSet H b a) (hq : q ∈ floorSet H b a)
    (hu : u ∈ floorSet H b a) (hv : v ∈ floorSet H b a)
    (g : goesUp H a A b B p q) (h : goesUp H a A b B q u)
    (k : goesUp H a A b B u v) : False := by
  let o := w.toTwoPairs
  obtain ⟨x,y,z,e,hf⟩ := o.middle_fork hp hq hu hv g h k
  obtain ⟨hxy,hxz,hyz⟩ := rest_ne3 o e
  have hx : x ∈ rest7 a A b B := by rw [e]; simp
  have hy : y ∈ rest7 a A b B := by rw [e]; simp
  have hz : z ∈ rest7 a A b B := by rw [e]; simp
  have sq := o.first_straight hp hq hu hv g h k
  have sv := o.last_straight hp hq hu hv g h k
  have hf' : fork7 H a x y z p u := by
    have h₁ := sq x hx y hy
    have h₂ := sq x hx z hz
    simp only [fork7,ch_add H a _ p q u] at hf ⊢
    grind only
  have hf'' := (o.fork_next hq hu hv h k e hf).2
  have eq1 := o.fork_sign hq hu h e hf
  have eq2 := o.fork_sign hp hu (up_trans g h) e hf'
  have eq3 := o.fork_sign hq hv (up_trans h k) e hf''
  have eq4 := eq2.trans eq1.symm
  have eq5 := neg_injective (eq1.symm.trans eq3)
  have aux (s t) (e' : rest7 a A b B = {s,t,z})
      (h₁ : code7 H s t p = code7 H s t q) (h₂ : code7 H s t u = code7 H s t v)
      (h₃ : change7 H a z u p < change7 H a s u p) :
      bracket7 (gap H s z p) (gap H s z u) (gap H s z i) (gap H s z r) := by
    have hs : s ∈ rest7 a A b B := by rw [e']; simp
    have e₁ := sq s hs z hz
    have e₂ := sv s hs z hz
    have n₁ := o.straight_ratio hp hq g sq e' h₁
    have n₂ := o.straight_ratio hu hv k sv e' h₂
    apply d.bracket (rest_ne3 o e').2.1
    · unfold change7 gap at e₁; unfold gap; linarith
    · unfold change7 gap at e₂; unfold gap; linarith
    · unfold change7 gap at h₃; unfold gap; linarith
    · intro he
      apply cnz7 o.mat s z q
      linear_combination n₁ - he
    · intro he
      apply cnz7 o.mat s z v
      linear_combination n₂ - he
  have b₁ := aux x y e eq4 eq5 hf'.2
  have fx (k) : code7 H y x k = (code7 H x y k)⁻¹ := by rw [code7,code7,inv_div]
  have b₂ := aux y x (by rw [e,insert_comm x y]) (by rw [fx,fx,eq4]) (by rw [fx,fx,eq5])
    (by rw [hf'.1]; exact hf'.2)
  have e₁ := sq x hx y hy
  have e₂ := sv x hx y hy
  have e₃ := hf'.1
  have e₄ := hf'.2
  apply d.bad o hp hq hu hv e
  apply d.out (fun he => hxy (w.single x hx y he)) b₁ b₂
  all_goals simp only [change7,gap] at e₁ e₂ e₃ e₄ ⊢; linarith

private lemma sorted_four {D : Finset (ZMod 7)} (h : D.card = 4) (f : ZMod 7 → ℝ) :
    ∃ p q u v, p ≠ q ∧ p ≠ u ∧ p ≠ v ∧ q ≠ u ∧ q ≠ v ∧ u ≠ v ∧
      D = {p,q,u,v} ∧ f p ≤ f q ∧ f q ≤ f u ∧ f u ≤ f v := by
  obtain ⟨p,hp,hm⟩ := exists_min_image D f (card_pos.mp (by omega))
  have hc := card_erase_of_mem hp
  rw [h] at hc
  obtain ⟨q,u,v,hqu,hqv,huv,he,h₁,h₂⟩ := sorted_three hc f
  have hq := mem_erase.mp (show q ∈ D.erase p by rw [he]; simp)
  have hu := mem_erase.mp (show u ∈ D.erase p by rw [he]; simp)
  have hv := mem_erase.mp (show v ∈ D.erase p by rw [he]; simp)
  exact ⟨p,q,u,v,hq.1.symm,hu.1.symm,hv.1.symm,hqu,hqv,huv,by rw [← insert_erase hp,he],
    hm q hq.2,h₁,h₂⟩



private lemma Pairs5.no_wide (w : Pairs5 H a A b B)
    (hi : i ≠ I) (he : layer Hᵀ i = {i,I})
    (hn : ∀ x ∉ layer Hᵀ i, ∀ y, wt Hᵀ x = wt Hᵀ y → x = y)
    (h₀ : i ∉ floorSet H b a) : False := by
  let o := w.toTwoPairs
  have hsub : floorSet H b a ⊆ (layer Hᵀ i)ᶜ := by
    intro t ht
    exact mem_compl.mpr fun he => h₀ (floor_same ht ((mem_layer _ _).mp he))
  have h₁ : 4 ≤ (floorSet H b a).card := by
    by_contra! hh
    obtain ⟨x,hx,y,_,hne,hw⟩ := o.contains_pair (by omega)
    exact hne (hn x (mem_compl.mp (hsub hx)) y hw)
  obtain ⟨D,hD,hc⟩ := exists_subset_card_eq h₁
  obtain ⟨p,q,u,v,hpq,hpu,hpv,hqu,hqv,huv,hd,hp,hq,hu⟩ := sorted_four hc
    (fun t => ∑ l ∈ rest7 a A b B, gap H l a t)
  have mp := hD (show p ∈ D by rw [hd]; simp)
  have mq := hD (show q ∈ D by rw [hd]; simp)
  have mu := hD (show u ∈ D by rw [hd]; simp)
  have mv := hD (show v ∈ D by rw [hd]; simp)
  have hs := Subset.trans hD hsub
  have hr : ((layer Hᵀ i)ᶜ \ D).card = 1 := by
    rw [card_sdiff_of_subset hs,card_compl,ZMod.card,he,card_eq_two.mpr ⟨i,I,hi,rfl⟩,hc]
  obtain ⟨r,hr⟩ := card_eq_one.mp hr
  have nr : r ∈ (layer Hᵀ i)ᶜ \ D := by rw [hr]; simp
  simp only [mem_sdiff,mem_compl,he,hd,mem_insert,mem_singleton,not_or] at nr
  have cover (t) : t = p ∨ t = q ∨ t = u ∨ t = v ∨ t = i ∨ t = I ∨ t = r := by
    have hh : t ∈ (layer Hᵀ i)ᶜ \ D ↔ t ∈ ({r} : Finset _) := by rw [hr]
    simp only [mem_sdiff,mem_compl,he,hd,mem_insert,mem_singleton] at hh
    tauto
  have eq : wt Hᵀ i = wt Hᵀ I := ((mem_layer _ _).mp (by rw [he]; simp)).symm
  have hx : SevenSlots H p q u v i I r := ⟨o.mat,cover,hpq,huv,hi,nr.2.1,nr.2.2.1,
    nr.2.2.2.1,nr.2.2.2.2,nr.1.1,nr.1.2,eq⟩
  exact hx.impossible w mp mq mu mv
    (o.rise mp mq (fun e => hpq (hn p (mem_compl.mp (hsub mp)) q e)) hp)
    (o.rise mq mu (fun e => hqu (hn q (mem_compl.mp (hsub mq)) u e)) hq)
    (o.rise mu mv (fun e => huv (hn u (mem_compl.mp (hsub mu)) v e)) hu)

private lemma no_five_six (h : CHad H) (hr : ∀ a, (layer H a).card ≤ 2)
    (hc : ∀ a, (layer Hᵀ a).card ≤ 2) (hr5 : countLayers H = 5)
    (hc6 : countLayers Hᵀ = 6) : False := by
  obtain ⟨i,I,hi,he,hs⟩ := pair_six h.transpose hc hc6
  obtain ⟨a,A,b,B,w⟩ := pairs_five h hr hr5
  by_cases hh : i ∈ floorSet H b a
  · exact w.flip.no_wide hi he hs (fun hx => w.toTwoPairs.floor_disj hh hx)
  exact w.no_wide hi he hs hh



private lemma layers_at_most (H : Matrix (ZMod 7) (ZMod 7) ℂ) : countLayers H ≤ 7 := by
  unfold countLayers
  exact card_image_le.trans_eq (by rw [card_univ,ZMod.card])

private lemma remaining_layers (h : CHad H) (hr : 3 < countLayers H) (hc : 3 < countLayers Hᵀ)
    (hr2 : ∀ a, (layer H a).card ≤ 2) (hc2 : ∀ a, (layer Hᵀ a).card ≤ 2) :
    (countLayers H = 4 ∧ countLayers Hᵀ = 4) ∨ (countLayers H = 5 ∧ countLayers Hᵀ = 5) ∨
    (6 ≤ countLayers H ∧ 6 ≤ countLayers Hᵀ) := by
  have hc7 := less_seven h hr2
  have hr7 := less_seven h.transpose hc2
  have h45 := no_four_five h hr2 hc2
  have h54 := no_four_five h.transpose hc2 hr2
  have h46 := no_four_six h hr2 hc2
  have h64 := no_four_six h.transpose hc2 hr2
  have h56 := no_five_six h hr2 hc2
  have h65 := no_five_six h.transpose hc2 hr2
  simp only [transpose_transpose] at hr7 h54 h64 h65
  clear h hr2 hc2
  have aux {y z : ℕ} (hy : 3 < y) (hz : 3 < z) (h1 : y ≤ 5 → z < 7) (h2 : z ≤ 5 → y < 7)
      (h3 : y = 4 → z = 5 → False) (h4 : z = 4 → y = 5 → False)
      (h5 : y = 4 → z = 6 → False) (h6 : z = 4 → y = 6 → False)
      (h7 : y = 5 → z = 6 → False) (h8 : z = 5 → y = 6 → False) :
      (y = 4 ∧ z = 4) ∨ (y = 5 ∧ z = 5) ∨ (6 ≤ y ∧ 6 ≤ z) := by
    clear * - hy hz h1 h2 h3 h4 h5 h6 h7 h8
    grind only
  exact aux hr hc hc7 hr7 h45 h54 h46 h64 h56 h65



/-! Three double classes and one singleton class on each side. On the double classes the row
ratios are normalized by their value at the singleton column. -/
namespace Quad

private noncomputable def rat (H : Matrix (ZMod 7) (ZMod 7) ℂ) (a A r p : ZMod 7) :=
  code7 H a A p / code7 H a A r

private lemma rat_ne (h : CHad H) (a A r p) : rat H a A r p ≠ 0 :=
  div_ne_zero (cnz7 h _ _ _) (cnz7 h _ _ _)

private lemma rat_rev (a A r p) :
    rat (invertEntries H) a A r p = (rat H a A r p)⁻¹ := by
  simp [rat,code7_neg,div_eq_mul_inv,mul_comm]

private lemma rat_swap (h : CHad H) (a A r p P s) :
    rat Hᵀ p P s A / rat Hᵀ p P s a = rat H a A r P / rat H a A r p := by
  unfold rat
  rw [div_div_div_cancel_right₀ (cnz7 h.transpose _ _ _),
    div_div_div_cancel_right₀ (cnz7 h _ _ _),cross_codes h]

private def Split (x y : k7) := x + y = -1 ∧ x * y = 1

private lemma Split.rev {x y} (h : Split x y) : Split x⁻¹ y⁻¹ := by
  have ex := inv_eq_of_mul_eq_one_right h.2
  have ey := inv_eq_of_mul_eq_one_left h.2
  rw [ex,ey]
  exact ⟨(add_comm _ _).trans h.1,(mul_comm _ _).trans h.2⟩

private lemma Split.ne {x y} (h : Split x y) : x ≠ y := by
  intro e
  obtain ⟨hs,hp⟩ := h
  apply ne_three_k7
  linear_combination -(x-y)*e + (x+y-1)*hs - 4*hp

private lemma Split.pass {x y ε u v : k7} (h : Split x y) (he : ε^2 = 1)
    (eq : (x-ε)*u + (y-ε)*v = 0) : ε*v = x*u := by
  have hn : y ≠ ε := by
    rintro rfl
    apply h.ne
    apply mul_right_cancel₀ (show y ≠ 0 from left_ne_zero_of_mul_eq_one ((mul_comm _ _).trans h.2))
    rw [h.2,← sq,he]
  apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
  linear_combination ε*eq + u*he - u*h.2

variable {P Q s : ZMod 7}

private lemma transfer_low (h : CHad H) (hab : wt H a ≠ wt H b) (ha : wt H A = wt H a)
    {S : Finset (ZMod 7)} (hd : p ≠ P) (hp : p ∉ S) (hP : P ∉ S) (hf : floorSet H a b = insert p (insert P S))
    {ε : k7} (he : ε^2 = 1)
    (hm : Split (rat H a A r p) (rat H a A r P))
    (hu : ∀ t ∈ S, rat H a A r t = ε) :
    ε * (rat Hᵀ p P s a / rat Hᵀ p P s b) = rat H a A r p ∧
    ε * (rat Hᵀ p P s A / rat Hᵀ p P s b) = rat H a A r P := by
  have hh (i) (hi : wt H i = wt H a) :
      code7 H b i p + code7 H b i P + ∑ u ∈ S, code7 H b i u = 0 := by
    have hs := low_sum7 h i b (fun e => hab (by rw [← hi,e]))
    have hl : floorSet H i b = insert p (insert P S) := by simpa [floorSet,gap,hi] using hf
    rw [hl,sum_insert (by simp [hd,hp]),sum_insert hP] at hs
    simpa only [add_assoc] using hs
  have mul (t) : rat H a A r t * code7 H b a t = code7 H b A t / code7 H a A r := by
    unfold rat code7
    field_simp [lnz7 h]
  have hx := hh A ha
  have mx := congrArg (· / code7 H a A r) hx
  have hsum : (∑ u ∈ S, code7 H b A u)/code7 H a A r = ε * ∑ u ∈ S, code7 H b a u := by
    rw [sum_div,mul_sum]
    exact sum_congr rfl fun u h => by rw [← mul,hu u h]
  rw [add_div,add_div,zero_div,hsum,← mul,← mul] at mx
  have hp := hm.pass (u:=code7 H b a p) (v:=code7 H b a P) he (by
    linear_combination mx - ε * hh a rfl)
  have hn := rat_ne h
  have hx' : ε * (rat Hᵀ p P s a / rat Hᵀ p P s b) = rat H a A r p := by
    unfold rat
    rw [div_div_div_cancel_right₀ (cnz7 h.transpose _ _ _),cross_codes h,
      ← mul_div_assoc, div_eq_iff (cnz7 h _ _ _)]
    exact hp
  refine ⟨hx',?_⟩
  rw [← div_mul_div_cancel₀ (rat_ne h.transpose p P s a),
    rat_swap h a A r p P s,mul_left_comm,hx',div_mul_cancel₀ _ (hn _ _ _ _)]




private lemma transfer (h : CHad H) (hab : wt H a ≠ wt H b) (ha : wt H A = wt H a)
    {S : Finset (ZMod 7)} (hd : p ≠ P) (hp : p ∉ S) (hP : P ∉ S)
    (hf : floorSet H a b = insert p (insert P S) ∨ floorSet H b a = insert p (insert P S))
    {ε : k7} (he : ε^2 = 1)
    (hm : Split (rat H a A r p) (rat H a A r P))
    (hu : ∀ t ∈ S, rat H a A r t = ε) :
    ε * (rat Hᵀ p P s a + rat Hᵀ p P s A) = -rat Hᵀ p P s b := by
  have hc : ε * (rat Hᵀ p P s a / rat Hᵀ p P s b) = rat H a A r p ∧
      ε * (rat Hᵀ p P s A / rat Hᵀ p P s b) = rat H a A r P := by
    rcases hf with hf|hf
    · exact transfer_low h hab ha hd hp hP hf he hm hu
    have hab' : wt (invertEntries H) a ≠ wt (invertEntries H) b := by
      simpa only [Ne,funext_iff,wt_neg,neg_inj] using hab
    have ha' : wt (invertEntries H) A = wt (invertEntries H) a := by
      ext t; rw [wt_neg,wt_neg,ha]
    have hi := transfer_low (s:=s) (r:=r) (chad_invert h) hab' ha' hd hp hP
      (by rw [floor_neg,hf]) (ε:=ε⁻¹) (by rw [inv_pow,he,inv_one])
      (by rw [rat_rev,rat_rev]; exact hm.rev)
      (fun t ht => by rw [rat_rev,hu t ht])
    rw [show (invertEntries H)ᵀ = invertEntries Hᵀ from rfl] at hi
    have dv (x y : k7) : x⁻¹ / y⁻¹ = (x/y)⁻¹ := by rw [inv_div_inv,inv_div]
    simpa only [rat_rev,dv,← mul_inv,_root_.inv_inj] using hi
  have hn := rat_ne h.transpose p P s b
  rw [← mul_div_assoc,div_eq_iff hn,← mul_div_assoc,div_eq_iff hn] at hc
  linear_combination hc.1 + hc.2 + rat Hᵀ p P s b * hm.1



private structure Axis (H : Matrix (ZMod 7) (ZMod 7) ℂ) where
  mat : CHad H
  f : Fin 4 → ZMod 7
  g : Fin 4 → ZMod 7
  last : g 3 = f 3
  dif : Function.Injective (fun i => wt H (f i))
  row : ∀ i, wt H (g i) = wt H (f i)
  pair : ∀ i, i ≠ 3 → f i ≠ g i ∧ layer H (f i) = {f i,g i}
  cover : ∀ t, ∃ i, t = f i ∨ t = g i

variable (X : Axis H) (Y : Axis Hᵀ)

set_option maxHeartbeats 1000000 in
private lemma axis_exists (h : CHad H) (h₂ : ∀ a, (layer H a).card ≤ 2)
    (hc : countLayers H = 4) (F : ZMod 7 → ℝ) :
    ∃ X : Axis H, F (X.f 0) ≤ F (X.f 1) ∧ F (X.f 1) ≤ F (X.f 2) := by
  obtain ⟨a,A,b,B,c,C,r,ab,bc,ac,e,h₁,h₂'⟩ := three_pairs_of_four h h₂ hc F
  have hr : r ∈ rest7 a A c C := by rw [e]; simp
  simp only [rest7,mem_compl,mem_insert,mem_singleton,not_or] at hr
  have hh := ac.rest
  rw [e] at hh
  have hn : r ≠ b := by
    rintro rfl
    simp [ab.bb.symm] at hh
  have hm : r ≠ B := by
    rintro rfl
    simp [ab.bb] at hh
  have ha : wt H r ≠ wt H a := by rw [Ne,← mem_layer,ab.one]; simp [hr.1,hr.2.1]
  have hb : wt H r ≠ wt H b := by rw [Ne,← mem_layer,ab.two]; simp [hn,hm]
  have hd : wt H r ≠ wt H c := by rw [Ne,← mem_layer,ac.two]; simp [hr.2.2.1,hr.2.2.2]
  refine ⟨⟨h,![a,b,c,r],![A,B,C,r],rfl,?_,?_,?_,?_⟩,h₁,h₂'⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [ab.diff,ac.diff,bc.diff,ha,hb,hd,ab.diff.symm,ac.diff.symm,bc.diff.symm,
        ha.symm,hb.symm,hd.symm] at hij ⊢
  · intro i
    fin_cases i
    · exact ab.row
    · exact bc.row
    · exact ac.flip.row
    · rfl
  · intro i hi
    fin_cases i
    · exact ⟨ab.aa,ab.one⟩
    · exact ⟨bc.aa,bc.one⟩
    · exact ⟨ac.bb,ac.two⟩
    · exact (hi rfl).elim
  intro t
  have he : t ∈ rest7 a A c C ↔ t ∈ ({b,B,r} : Finset _) := by rw [e]
  simp only [rest7,mem_compl,mem_insert,mem_singleton] at he
  have hcov : t = a ∨ t = A ∨ t = b ∨ t = B ∨ t = c ∨ t = C ∨ t = r := by clear * - he; tauto
  rcases hcov with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨0,.inl rfl⟩
  · exact ⟨0,.inr rfl⟩
  · exact ⟨1,.inl rfl⟩
  · exact ⟨1,.inr rfl⟩
  · exact ⟨2,.inl rfl⟩
  · exact ⟨2,.inr rfl⟩
  · exact ⟨3,.inl rfl⟩

variable {i₁ i₂ i₃ l m n : Fin 4}

private lemma Axis.pairs (hl : l ≠ 3) (hm : m ≠ 3) (hd : l ≠ m) :
    TwoPairs H (X.f l) (X.g l) (X.f m) (X.g m) :=
  ⟨X.mat,(X.pair _ hl).2,(X.pair _ hm).2,(X.pair _ hl).1,(X.pair _ hm).1,
    fun e => hd (X.dif e)⟩

private def Three (l m n : Fin 4) : Prop :=
  l ≠ 3 ∧ m ≠ 3 ∧ n ≠ 3 ∧ l ≠ m ∧ l ≠ n ∧ m ≠ n

private lemma Three.cover (t : Three l m n) (d : Fin 4) :
    d = l ∨ d = m ∨ d = n ∨ d = 3 := by unfold Three at t; omega

private lemma Axis.sum (t : Three l m n) (F : ZMod 7 → k7) (hs : ∑ x, F x = 0) :
    F (X.f l) + F (X.g l) + F (X.f m) + F (X.g m) +
    F (X.f n) + F (X.g n) + F (X.f 3) = 0 := by
  obtain ⟨hl,hm,hn,hlm,hln,hmn⟩ := t
  let S : Finset (ZMod 7) := {X.f l,X.g l,X.f m,X.g m,X.f n,X.g n,X.f 3}
  have he : univ = S := by
    apply Subset.antisymm _ (subset_univ _)
    intro x _
    obtain ⟨d,hd⟩ := X.cover x
    have D := Three.cover ⟨hl,hm,hn,hlm,hln,hmn⟩ d
    rcases D with rfl|rfl|rfl|rfl <;> simp only [S,mem_insert,mem_singleton] <;>
      first | tauto | rw [X.last] at hd; tauto
  have hr (i) (hi : i ≠ 3) : X.f i ≠ X.f 3 ∧ X.g i ≠ X.f 3 := by
    have h : X.f 3 ∉ layer H (X.f i) := fun e => hi (X.dif ((mem_layer _ _).mp e).symm)
    rw [(X.pair _ hi).2] at h
    simp only [mem_insert,mem_singleton,not_or] at h
    exact ⟨Ne.symm h.1,Ne.symm h.2⟩
  obtain ⟨a1,a2,a3,a4⟩ := (X.pairs hl hm hlm).dist
  obtain ⟨b1,b2,b3,b4⟩ := (X.pairs hl hn hln).dist
  obtain ⟨c1,c2,c3,c4⟩ := (X.pairs hm hn hmn).dist
  rw [he] at hs
  simp [S,(X.pair _ hl).1,(X.pair _ hm).1,(X.pair _ hn).1,a1,a2,a3,a4,b1,b2,b3,b4,
    c1,c2,c3,c4,(hr _ hl).1,(hr _ hl).2,(hr _ hm).1,(hr _ hm).2,(hr _ hn).1,(hr _ hn).2] at hs
  simpa only [add_assoc] using hs



private noncomputable def diff (l m d : Fin 4) :=
  gap H (X.f l) (X.f m) (Y.f d)

private def EndSet (x : Fin 4 → ℝ) (P : Fin 4 → Prop) :=
  (∀ i, P i ↔ ∀ j, x i ≤ x j) ∨ (∀ i, P i ↔ ∀ j, x j ≤ x i)

private def Edge (x : Fin 4 → ℝ) (i : Fin 4) := EndSet x (fun j => j = i)

private def Double (x : Fin 4 → ℝ) (i j : Fin 4) := EndSet x (fun d => d = i ∨ d = j)

private lemma low_cover (l m : Fin 4) (P : Fin 4 → Prop)
    (e : ∀ i, P i ↔ ∀ j, diff X Y l m i ≤ diff X Y l m j) (x y t : ZMod 7)
    (hx : wt H x = wt H (X.f l)) (hy : wt H y = wt H (X.f m)) :
    t ∈ floorSet H x y ↔ ∃ i, P i ∧ (t = Y.f i ∨ t = Y.g i) := by
  have hg (i u) (hi : u = Y.f i ∨ u = Y.g i) : gap H x y u = diff X Y l m i := by
    have hh : wt Hᵀ u = wt Hᵀ (Y.f i) := by rcases hi with rfl|rfl; exact rfl; exact Y.row _
    unfold diff gap
    rw [hx,hy]
    simp only [← wt_transpose (H:=H),hh]
  rw [floor_mem]
  constructor
  · intro h
    obtain ⟨i,hi⟩ := Y.cover t
    refine ⟨i,(e _).mpr ?_,hi⟩
    intro j
    rw [← hg _ t hi,← hg j _ (.inl rfl)]
    exact h _
  rintro ⟨i,hp,hi⟩ u
  obtain ⟨j,hj⟩ := Y.cover u
  rw [hg _ _ hi,hg _ _ hj]
  exact (e _).mp hp j

private lemma end_cover {P : Fin 4 → Prop} (e : EndSet (diff X Y l m) P) (x y : ZMod 7)
    (hx : wt H x = wt H (X.f l)) (hy : wt H y = wt H (X.f m))
    (S : Finset (ZMod 7)) (hs : ∀ t, t ∈ S ↔ ∃ i, P i ∧ (t = Y.f i ∨ t = Y.g i)) :
    floorSet H x y = S ∨ floorSet H y x = S := by
  rcases e with he|he
  · exact .inl (Finset.ext fun t => (low_cover X Y _ _ P he x y t hx hy).trans (hs t).symm)
  have he' (i) : P i ↔ ∀ j, diff X Y m l i ≤ diff X Y m l j := by
    rw [he]
    apply forall_congr'
    intro j
    unfold diff gap
    constructor <;> intro hh <;> linarith
  exact .inr (Finset.ext fun t => (low_cover X Y _ _ P he' y x t hy hx).trans (hs t).symm)

private noncomputable def V (l i : Fin 4) := rat Hᵀ (Y.f l) (Y.g l) (X.f 3) (X.f i)
private noncomputable def w (l i : Fin 4) := rat Hᵀ (Y.f l) (Y.g l) (X.f 3) (X.g i)

private lemma v_last (l : Fin 4) : V X Y l 3 = 1 := div_self (cnz7 Y.mat _ _ _)

private lemma v_nz (l i : Fin 4) : V X Y l i ≠ 0 := rat_ne Y.mat _ _ _ _

private def Link (i l m : Fin 4) := V X Y i l = w X Y i l ∧
    V X Y i m = w X Y i m ∧ V X Y i l = -V X Y i m

private lemma link_of_edge (hd : l ≠ m) (hi : i₁ ≠ 3)
    (e : Edge (diff X Y l m) i₁) : Link X Y i₁ l m := by
  have aux (x y) (hx : wt H x = wt H (X.f l)) (hy : wt H y = wt H (X.f m)) :
      rat Hᵀ (Y.f i₁) (Y.g i₁) (X.f 3) x = -rat Hᵀ (Y.f i₁) (Y.g i₁) (X.f 3) y := by
    have ne : x ≠ y := fun e => hd (X.dif (hx.symm.trans (e ▸ hy)))
    have hh (u z) (hu : u ≠ z) (hs : floorSet H u z = {Y.f i₁,Y.g i₁}) :
        rat Hᵀ (Y.f i₁) (Y.g i₁) (X.f 3) u = -rat Hᵀ (Y.f i₁) (Y.g i₁) (X.f 3) z := by
      have hl := low_sum7 X.mat u z hu
      rw [hs,sum_pair (Y.pair _ hi).1] at hl
      have h₁ := cross_codes X.mat z u (Y.f i₁) (Y.g i₁)
      rw [show code7 H z u (Y.g i₁) = - code7 H z u (Y.f i₁) by linear_combination hl,
        neg_div,div_self (cnz7 X.mat _ _ _),div_eq_iff (cnz7 Y.mat _ _ _),neg_mul,one_mul] at h₁
      unfold rat
      rw [h₁,neg_div]
    rcases end_cover X Y e x y hx hy {Y.f i₁,Y.g i₁} (by simp) with h1|h2
    · exact hh x y ne h1
    exact (opp_symm).mpr (hh y x ne.symm h2)
  have h₁ := aux _ _ rfl rfl
  have h₂ := aux _ _ (X.row l) rfl
  have h₃ := aux _ _ rfl (X.row m)
  exact ⟨h₁.trans h₂.symm,neg_injective (h₁.symm.trans h₃),h₁⟩



private lemma sums (hi : i₁ ≠ 3) (t : Three l m n) :
    V X Y i₁ l + w X Y i₁ l + V X Y i₁ m + w X Y i₁ m + V X Y i₁ n + w X Y i₁ n + 1 = 0 ∧
    (V X Y i₁ l)⁻¹ + (w X Y i₁ l)⁻¹ + (V X Y i₁ m)⁻¹ + (w X Y i₁ m)⁻¹ +
      (V X Y i₁ n)⁻¹ + (w X Y i₁ n)⁻¹ + 1 = 0 := by
  let F := rat Hᵀ (Y.f i₁) (Y.g i₁) (X.f 3)
  obtain ⟨hs,ht⟩ := codes_sum Y.mat (Y.pair _ hi).1 (Y.row i₁).symm
  have h₁ : ∑ x, F x = 0 := by simp only [F,rat,← sum_div,hs,zero_div]
  have h₂ : ∑ x, (F x)⁻¹ = 0 := by
    simp only [F,rat,inv_div]
    simp only [div_eq_mul_inv,← mul_sum,ht,mul_zero]
  have hh : F (X.f 3) = 1 := v_last X Y i₁
  have a₁ := X.sum t _ h₁
  have a₂ := X.sum t _ h₂
  rw [hh] at a₁
  rw [hh,inv_one] at a₂
  exact ⟨a₁,a₂⟩

private lemma mixed (hi : i₁ ≠ 3) (t : Three l m n) (h : Link X Y i₁ l m) :
    Split (V X Y i₁ n) (w X Y i₁ n) := by
  obtain ⟨hs,ht⟩ := sums X Y hi t
  obtain ⟨e,f,g⟩ := h
  rw [← e,← f,g,inv_neg] at ht
  have h₁ : V X Y i₁ n + w X Y i₁ n = -1 := by linear_combination hs + e + f - 2*g
  have h₂ : (V X Y i₁ n)⁻¹ + (w X Y i₁ n)⁻¹ = -1 := by linear_combination ht
  have hn := v_nz X Y i₁ n
  have hm : w X Y i₁ n ≠ 0 := rat_ne Y.mat _ _ _ _
  field_simp at h₂
  exact ⟨h₁,by linear_combination h₂ - h₁⟩

private lemma rank (h : Split (V X Y i₁ l) (w X Y i₁ l)) :
    V Y X l i₁ ≠ w Y X l i₁ := by
  intro e
  have hr : w X Y i₁ l / V X Y i₁ l = w Y X l i₁ / V Y X l i₁ :=
    rat_swap X.mat (X.f l) (X.g l) (Y.f 3) (Y.f i₁) (Y.g i₁) (X.f 3)
  rw [← e,div_self (v_nz Y X l i₁),div_eq_iff (v_nz X Y i₁ l),one_mul] at hr
  exact h.ne hr.symm

private lemma three_neg (hi : i₁ ≠ 3) (t : Three l m n)
    (h₁ : Link X Y i₁ l 3) (h₂ : Link X Y i₁ m 3) (h₃ : Link X Y i₁ n 3) : False := by
  have hs := (sums X Y hi t).1
  rw [← h₁.1,← h₂.1,← h₃.1,h₁.2.2,h₂.2.2,h₃.2.2,v_last] at hs
  apply (show (5 : k7) ≠ 0 by simpa only [Nat.cast_ofNat] using
    (mt (CharP.cast_eq_zero_iff k7 7 5).mp (by decide : ¬ 7 ∣ 5)))
  linear_combination -hs

private lemma three_link (h : Link X Y i₁ l m)
    (h₁ : Link X Y i₁ l 3) (h₂ : Link X Y i₁ m 3) : False := by
  have h₃ := h.2.2
  rw [h₁.2.2,h₂.2.2,v_last] at h₃
  exact ne_two_k7 (by linear_combination -h₃)

private lemma pass (hl : l ≠ m) (hi : i₁ ≠ 3) (hj : i₂ ≠ 3) (hd : i₁ ≠ i₂)
    (e : Double (diff X Y l m) i₁ i₂)
    (hm : Split (V Y X l i₁) (w Y X l i₁))
    {ε : k7} (he : ε^2 = 1) (hu : V Y X l i₂ = ε) (hv : w Y X l i₂ = ε) :
    ε * (V X Y i₁ l + w X Y i₁ l) = -V X Y i₁ m := by
  have hf := end_cover X Y e _ _ rfl rfl {Y.f i₁,Y.g i₁,Y.f i₂,Y.g i₂} (by
    intro t; simp only [mem_insert,mem_singleton,or_and_right,exists_or,exists_eq_left]; tauto)
  obtain ⟨e₁,e₂,e₃,e₄⟩ := (Y.pairs hi hj hd).dist
  apply transfer (S:={Y.f i₂,Y.g i₂}) X.mat (fun h => hl (X.dif h)) (X.row _) (Y.pair _ hi).1
    (by simp [e₁,e₂]) (by simp [e₃,e₄]) hf he hm
  intro t ht
  simp only [mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl
  · exact hu
  exact hv



/-! Each pair of differences admits 48 feasible weak orders. In the tables below each bit stands
for one weak order. The case where all four values lie in Fin 4 is checked first, and the general
case follows by an order-preserving embedding. -/

private def num (i j : Fin 4) : ℕ :=
  if i = 3 then 3 + j.val else if j = 3 then 3 + i.val else i.val + j.val - 1

private def cmpBits (i j : Fin 4) (s : Fin 3) : ℕ :=
  match num i j with
  | 0 => ![0xaccb86264b12,0x8488024,0x5334719134c9] s
  | 1 => ![0xfc0f9e400f20,0x20824042,0x3f0413db09d] s
  | 2 => ![0xf30cf9c00ce0,0x102003101,0xcf2043fc21e] s
  | 3 => ![0xfccb8e424000,0x11010849b22,0x224613924dd] s
  | 4 => ![0xf33479c03000,0x4408201c4e1,0x88b043e0b1e] s
  | _ => ![0xff0003ff000,0x300007c0001f,0xc00ff8000fe0] s

private def badOne (i : Fin 4) : ℕ := ![0x51d438eedf76,0xa4798a59fded,0x3f0367c273df,0] i

private def badTwo (i j : Fin 4) : ℕ :=
  match num i j with
  | 0 => 0xfffff7b7fffb
  | 1 => 0xffffdffdbfbf
  | _ => 0xfffeffffceff

private def sortedBits : ℕ := 0xa0098a400920

private def lookup (x : Fin 4 → Fin 4) : ℕ :=
  (0x196595d6b6d5ec5ad5ecb163ceaaa300000a00000a000003e63aa900000300000a000003e698e9000009000003000000088201857df75c6ef75cb9b08169a0006596175ad617b164d246b40f3aa34c000a680004d29d140f98e96400034c0000002200002e318a15f76271b0002610002201c615f79d71b08405a0c205a0000196185d64d54915134914103ce34d30000000800000b00000b18a28500000900000800000b1c62850000090000090000081c71850841010c21010c3081000000
    >>> (6 * ((x 0).val + 4 * (x 1).val + 16 * (x 2).val + 64 * (x 3).val))) % 64

variable {α : Type} [LinearOrder α]

private def side (x : Fin 4 → α) (P : Fin 4 → Prop) :=
  (∀ i, P i ↔ ∀ j, x i ≤ x j) ∨ (∀ i, P i ↔ ∀ j, x j ≤ x i)

private def live (x : Fin 4 → α) := (¬ ∀ i, x i = x 3) ∧ ¬side x (· = 3)

private def comparison (x y : α) : Fin 3 := if x < y then 0 else if x = y then 1 else 2

private def fits (x : Fin 4 → α) (d : ℕ) :=
  d < 48 ∧
  (∀ i j, i < j → ∀ s, (cmpBits i j s).testBit d = true ↔ comparison (x i) (x j) = s) ∧
  (∀ i, i ≠ 3 → (badOne i).testBit d = false → side x (· = i)) ∧
  (∀ i j, i ≠ 3 → j ≠ 3 → i ≠ j → (badTwo i j).testBit d = false →
    side x (fun t => t = i ∨ t = j)) ∧
  (x 0 ≤ x 1 → x 1 ≤ x 2 → sortedBits.testBit d = true)

private instance decSide (x : Fin 4 → Fin 4) (P : Fin 4 → Prop) [DecidablePred P] :
    Decidable (side x P) := by unfold side; infer_instance
private instance decLive (x : Fin 4 → Fin 4) : Decidable (live x) := by unfold live; infer_instance
set_option synthInstance.maxSize 4096 in
private instance decFits (x : Fin 4 → Fin 4) (d : ℕ) : Decidable (fits x d) := by
  unfold fits side
  infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private lemma valid_table : ∀ a b c d : Fin 4, live ![a,b,c,d] →
    fits ![a,b,c,d] (lookup ![a,b,c,d]) := by decide +kernel

private lemma exists_fits (x : Fin 4 → ℝ) (hx : live x) : ∃ d, fits x d := by
  let S := univ.image x
  have hc : S.card ≤ 4 := card_image_le.trans (by simp)
  let f : S ↪o Fin 4 := (S.orderIsoOfFin rfl).symm.toOrderEmbedding.trans
    (Fin.castLEOrderEmb hc)
  let y (i : Fin 4) := f ⟨x i,mem_image_of_mem x (mem_univ _)⟩
  have hle (i j) : y i ≤ y j ↔ x i ≤ x j := f.le_iff_le
  have hlt (i j) : y i < y j ↔ x i < x j := f.lt_iff_lt
  have he (i j) : y i = y j ↔ x i = x j := f.injective.eq_iff.trans Subtype.ext_iff
  have htab : live y → fits y (lookup y) := by
    have hy : ![y 0,y 1,y 2,y 3] = y := by funext i; fin_cases i <;> rfl
    simpa only [hy] using valid_table (y 0) (y 1) (y 2) (y 3)
  specialize htab (by simpa only [live,side,he,hle] using hx)
  exact ⟨lookup y,by simpa only [fits,side,comparison,he,hlt,hle] using htab⟩

/-- A clause holds if, in some direction, the actual index lies in the 48-bit set of that
direction. -/
private def Holds (f : ℕ → ℕ) (z : ℕ) := ∃ i, z.testBit (48*i + f i) = true

private def liftBits (i m : ℕ) := m <<< (48*i)

private def fullBits : ℕ := 2^48 - 1

private def resolve (i a b : ℕ) :=
  (a &&& b) ||| ((a ||| b) ^^^ ((a ||| b) &&& liftBits i fullBits))

variable {f : ℕ → ℕ} {z₁ z₂ : ℕ}

private lemma Holds.lift {i m : ℕ} (h : m.testBit (f i) = true) :
    Holds f (liftBits i m) := by
  exact ⟨i,by simp [liftBits,Nat.testBit_shiftLeft,h]⟩

private lemma Holds.either (h : Holds f z₁ ∨ Holds f z₂) : Holds f (z₁ ||| z₂) := by
  rcases h with ⟨i,hi⟩|⟨i,hi⟩ <;> exact ⟨i,by simp [hi,Nat.testBit_or]⟩

private lemma Holds.step (hf : ∀ i, f i < 48) (d : ℕ) (ha : Holds f z₁) (hb : Holds f z₂) :
    Holds f (resolve d z₁ z₂) := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  have hn (l) (hl : l ≠ d) : (liftBits d fullBits).testBit (48*l + f l) = false := by
    simp only [liftBits,fullBits,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,
      Bool.and_eq_false_imp,decide_eq_true_eq,decide_eq_false_iff_not]
    have := hf l
    omega
  by_cases h1 : i = d
  · by_cases h2 : j = d
    · subst i j
      exact ⟨d,by simp [resolve,Nat.testBit_or,Nat.testBit_and,hi,hj]⟩
    exact ⟨j,by simp [resolve,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,hn j h2,hj]⟩
  exact ⟨i,by simp [resolve,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,hn i h1,hi]⟩

private lemma Holds.empty (h : Holds f 0) : False := by
  obtain ⟨i,hi⟩ := h
  simp at hi

private lemma live_diff (h : l ≠ m) : live (diff X Y l m) := by
  constructor
  · intro ht
    have hh (u) : gap H (X.f l) (X.f m) u = diff X Y l m 3 := by
      obtain ⟨i,hi⟩ := Y.cover u
      have hu : wt Hᵀ u = wt Hᵀ (Y.f i) := by rcases hi with rfl|rfl; exact rfl; exact Y.row _
      rw [← ht i]
      simp only [diff,gap,← wt_transpose (H:=H),hu]
    have hz := hh 0
    rw [gap,wt_zero X.mat,wt_zero X.mat,sub_self] at hz
    apply h (X.dif _)
    exact funext fun u => sub_eq_zero.mp ((hh u).trans hz.symm)
  intro he
  have e := end_cover X Y (l:=l) (m:=m) (P:=(· = 3)) he _ _ rfl rfl {Y.f 3}
    (by simp [Y.last])
  rcases e with e|e
  · have hh := floor_bound X.mat (X.f l) (X.f m)
    simp [e] at hh
  · have hh := floor_bound X.mat (X.f m) (X.f l)
    simp [e] at hh

private def Labels (f : ℕ → ℕ) (o : ℕ) :=
  ∀ l m, l < m → fits (diff X Y l m) (f (o + num l m))

private def first : ℕ → Fin 4
  | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 0 | 4 => 1 | _ => 2

private def second : ℕ → Fin 4
  | 0 => 1 | 1 => 2 | 2 => 2 | _ => 3

private lemma labels_exist : ∃ f : ℕ → ℕ,
    (∀ i, f i < 48) ∧ Labels X Y f 0 ∧ Labels Y X f 6 := by
  have ht (u v : Fin 4) : ∃ k, k < 48 ∧ (u < v → fits (diff X Y u v) k) := by
    by_cases h : u < v
    · obtain ⟨k,hk⟩ := exists_fits _ (live_diff X Y h.ne)
      exact ⟨k,hk.1,fun _ => hk⟩
    exact ⟨0,by decide,fun e => (h e).elim⟩
  have hu (u v : Fin 4) : ∃ k, k < 48 ∧ (u < v → fits (diff Y X u v) k) := by
    by_cases h : u < v
    · obtain ⟨k,hk⟩ := exists_fits _ (live_diff Y X h.ne)
      exact ⟨k,hk.1,fun _ => hk⟩
    exact ⟨0,by decide,fun e => (h e).elim⟩
  choose k hk hv using ht
  choose j hj hw using hu
  refine ⟨fun i => if i < 6 then k (first i) (second i) else j (first (i-6)) (second (i-6)),
    fun i => ?_,?_,?_⟩
  · dsimp only
    split
    · exact hk _ _
    exact hj _ _
  · intro a b h
    fin_cases a <;> fin_cases b <;> first | exact (absurd h (by decide)) | exact hv _ _ h
  intro a b h
  fin_cases a <;> fin_cases b <;> first | exact (absurd h (by decide)) | exact hw _ _ h



private lemma num_swap (i j) : num i j = num j i := by
  unfold num
  split_ifs <;> omega

private lemma end_swap {P : Fin 4 → Prop} (e : EndSet (diff X Y l m) P) :
    EndSet (diff X Y m l) P := by
  have hh (i j) : diff X Y m l i ≤ diff X Y m l j ↔ diff X Y l m j ≤ diff X Y l m i := by
    unfold diff gap
    constructor <;> intro h <;> linarith
  simpa only [EndSet,hh,or_comm] using e

private def solo (o : ℕ) (i l m : Fin 4) := liftBits (o + num l m) (badOne i)
private def duo (o : ℕ) (i j l m : Fin 4) := liftBits (o + num l m) (badTwo i j)

variable {X : Axis H} {Y : Axis Hᵀ} {o o' : ℕ}

private lemma Labels.link (u : Labels X Y f o) (hi : i₁ ≠ 3) (hl : l ≠ m)
    (h : ¬ Holds f (solo o i₁ l m)) : Link X Y i₁ l m := by
  apply link_of_edge X Y hl hi
  have hh : (badOne i₁).testBit (f (o + num l m)) = false :=
    Bool.eq_false_iff.mpr fun he => h (Holds.lift he)
  rcases lt_or_gt_of_ne hl with hlt|hgt
  · exact (u l m hlt).2.2.1 i₁ hi hh
  rw [num_swap] at hh
  exact end_swap X Y ((u m l hgt).2.2.1 i₁ hi hh)

private lemma Labels.double (u : Labels X Y f o) (hi : i₁ ≠ 3) (hj : i₂ ≠ 3)
    (hd : i₁ ≠ i₂) (hl : l ≠ m) (h : ¬ Holds f (duo o i₁ i₂ l m)) :
    Double (diff X Y l m) i₁ i₂ := by
  have hh : (badTwo i₁ i₂).testBit (f (o + num l m)) = false :=
    Bool.eq_false_iff.mpr fun he => h (Holds.lift he)
  rcases lt_or_gt_of_ne hl with hlt|hgt
  · exact (u l m hlt).2.2.2.1 i₁ i₂ hi hj hd hh
  rw [num_swap] at hh
  exact end_swap X Y ((u m l hgt).2.2.2.1 i₁ i₂ hi hj hd hh)

private def Fact (f : ℕ → ℕ) := {z : ℕ // Holds f z}

private lemma denied (h : ¬ Holds f (z₁ ||| z₂)) : ¬ Holds f z₁ ∧ ¬ Holds f z₂ :=
  ⟨fun e => h (Holds.either (.inl e)),fun e => h (Holds.either (.inr e))⟩

private lemma cmp_eq (u : Labels X Y f o) (v' : Labels Y X f o') (hl : l < m) (hi : i₁ < i₂)
    (z : Fin 3) :
    (cmpBits i₁ i₂ z).testBit (f (o + num l m)) =
      (cmpBits l m z).testBit (f (o' + num i₁ i₂)) := by
  rw [Bool.eq_iff_iff,(u _ _ hl).2.1 _ _ hi z,(v' _ _ hi).2.1 _ _ hl z]
  have hlt : diff X Y l m i₁ < diff X Y l m i₂ ↔ diff Y X i₁ i₂ l < diff Y X i₁ i₂ m := by
    simp only [diff,gap,wt_transpose]
    constructor <;> intro h <;> linarith
  have he : diff X Y l m i₁ = diff X Y l m i₂ ↔ diff Y X i₁ i₂ l = diff Y X i₁ i₂ m := by
    simp only [diff,gap,wt_transpose]
    constructor <;> intro h <;> linarith
  simp only [comparison,hlt,he]

private def cmpFact (u : Labels X Y f o) (v' : Labels Y X f o') (l m i j : Fin 4) (z : Fin 3)
    (hl : l < m) (hi : i < j) : Fact f :=
  ⟨liftBits (o + num l m) (fullBits ^^^ cmpBits i j z) ||| liftBits (o' + num i j) (cmpBits l m z),
   Holds.either (by
    have h := cmp_eq u v' hl hi z
    by_cases hh : (cmpBits i j z).testBit (f (o + num l m)) = true
    · exact .inr (Holds.lift (h.symm.trans hh))
    exact .inl (Holds.lift (by
      rw [Nat.testBit_xor,fullBits,Nat.testBit_two_pow_sub_one,decide_eq_true (u _ _ hl).1,
        Bool.eq_false_iff.mpr hh]; rfl)) )⟩



private instance decThree (l m n) : Decidable (Three l m n) := by unfold Three; infer_instance

private def jointFact (u : Labels X Y f o) (a i j : Fin 4) (ha : a ≠ 3)
    (hi : i ≠ 3) (hj : j ≠ 3) (hd : i ≠ j) : Fact f :=
  ⟨solo o a i j ||| (solo o a i 3 ||| solo o a j 3),by
    by_contra h
    obtain ⟨e,h⟩ := denied h
    obtain ⟨e₁,e₂⟩ := denied h
    exact three_link X Y (u.link ha hd e) (u.link ha hi e₁) (u.link ha hj e₂)⟩

private def crossFact (u : Labels X Y f o) (a i j b c : Fin 4) (ha : a ≠ 3)
    (hi : Three b c i) (hd : i ≠ j) : Fact f :=
  ⟨solo o a b c ||| solo o a i j,by
    by_contra h
    obtain ⟨e,e'⟩ := denied h
    exact (mixed X Y ha hi (u.link ha hi.2.2.2.1 e)).ne (u.link ha hd e').1⟩

private def rankFact (u : Labels X Y f o) (v' : Labels Y X f o') (a i j b c : Fin 4)
    (ha : a ≠ 3) (hi : Three b c i) (hd : a ≠ j) : Fact f :=
  ⟨solo o a b c ||| solo o' i a j,by
    by_contra h
    obtain ⟨e,e'⟩ := denied h
    exact rank X Y (mixed X Y ha hi (u.link ha hi.2.2.2.1 e)) (v'.link hi.2.2.1 hd e').1⟩

private def plusFact (u : Labels X Y f o) (v' : Labels Y X f o') (a b c i j k : Fin 4)
    (hs : Three b c a) (ht : Three j k i) : Fact f :=
  ⟨solo o' i b c ||| (duo o a b i j ||| (solo o a j k ||| (solo o a j 3 ||| solo o' i c 3))),by
    by_contra h
    obtain ⟨p,h⟩ := denied h
    obtain ⟨d,h⟩ := denied h
    obtain ⟨q,h⟩ := denied h
    obtain ⟨r,t⟩ := denied h
    obtain ⟨hb,hc,ha,hbc,hba,hca⟩ := hs
    obtain ⟨hj,hk,hi,hjk,hji,hki⟩ := ht
    have l₁ := v'.link hi hbc p
    have l₂ := u.link ha hjk q
    have h₁ := mixed Y X hi ⟨hb,hc,ha,hbc,hba,hca⟩ l₁
    have h₂ := mixed X Y ha ⟨hj,hk,hi,hjk,hji,hki⟩ l₂
    have hx : V Y X i b = 1 := by rw [l₁.2.2,(v'.link hi hc t).2.2,v_last Y X i,neg_neg]
    have hy := pass X Y hji.symm ha hb hba.symm (u.double ha hb hba.symm hji.symm d)
      h₁ (by norm_num) hx (l₁.1.symm.trans hx)
    rw [h₂.1,(u.link ha hj r).2.2,v_last] at hy
    apply ne_two_k7
    linear_combination -hy⟩


private def minusFact (u : Labels X Y f o) (v' : Labels Y X f o') (a b c i j k : Fin 4)
    (hs : Three b c a) (ht : Three j k i) : Fact f :=
  ⟨solo o' i b c ||| (duo o a b i j ||| (solo o a j k ||| (solo o a k 3 ||| solo o' i b 3))),by
    by_contra h
    obtain ⟨p,h⟩ := denied h
    obtain ⟨d,h⟩ := denied h
    obtain ⟨q,h⟩ := denied h
    obtain ⟨r,t⟩ := denied h
    obtain ⟨hb,hc,ha,hbc,hba,hca⟩ := hs
    obtain ⟨hj,hk,hi,hjk,hji,hki⟩ := ht
    have l₁ := v'.link hi hbc p
    have l₂ := u.link ha hjk q
    have h₁ := mixed Y X hi ⟨hb,hc,ha,hbc,hba,hca⟩ l₁
    have h₂ := mixed X Y ha ⟨hj,hk,hi,hjk,hji,hki⟩ l₂
    have hx : V Y X i b = -1 := by rw [(v'.link hi hb t).2.2,v_last Y X i]
    have hy := pass X Y hji.symm ha hb hba.symm (u.double ha hb hba.symm hji.symm d)
      h₁ (by norm_num) hx (l₁.1.symm.trans hx)
    rw [h₂.1,l₂.2.2,(u.link ha hk r).2.2,v_last] at hy
    apply ne_two_k7
    linear_combination hy⟩

private lemma negative_step (u : Labels X Y f o) (v' : Labels Y X f o')
    (hs : Three i₂ i₃ i₁) (hl : l ≠ 3) (ht : l ≠ m)
    (hf : ¬Holds f (solo o' l i₂ i₃ ||| (duo o i₁ i₂ l m ||| solo o' l i₂ 3))) :
    V X Y i₁ l + w X Y i₁ l = V X Y i₁ m := by
  obtain ⟨e,h⟩ := denied hf
  obtain ⟨d,h⟩ := denied h
  have hi := hs.2.2.1
  have hd := Ne.symm hs.2.2.2.2.1
  have h₁ := v'.link hl hs.2.2.2.1 e
  have hx : V Y X l i₂ = -1 := by rw [(v'.link hl hs.1 h).2.2,v_last Y X l]
  have hh := pass X Y ht hi hs.1 hd (u.double hi hs.1 hd ht d) (mixed Y X hl hs h₁)
    (by norm_num) hx (h₁.1.symm.trans hx)
  linear_combination -hh

private def twiceFact (u : Labels X Y f o) (v' : Labels Y X f o')
    (a b c i j k d e : Fin 4) (hs : Three b c a) (ht : Three j k i) (hd : Three d e a) :
    Fact f :=
  ⟨solo o a j 3 ||| ((solo o' i b c ||| (duo o a b i j ||| solo o' i b 3)) |||
    (solo o' k d e ||| (duo o a d k j ||| solo o' k d 3))),by
    by_contra h
    obtain ⟨r,h⟩ := denied h
    obtain ⟨h₁,h₂⟩ := denied h
    have hx := negative_step u v' hs ht.2.2.1 (Ne.symm ht.2.2.2.2.1) h₁
    have hy := negative_step u v' hd ht.2.1 (Ne.symm ht.2.2.2.1) h₂
    have l := u.link hs.2.2.1 ht.1 r
    have hz := (sums X Y hs.2.2.1 ht).1
    have hv := l.2.2
    rw [v_last] at hv
    apply ne_three_k7
    linear_combination hx + hy - hz - l.1 + 4*hv⟩

private def orderFact (u : Labels X Y f 0) (h : diff X Y 0 1 0 ≤ diff X Y 0 1 1)
    (k : diff X Y 0 1 1 ≤ diff X Y 0 1 2) : Fact f :=
  ⟨liftBits (0 + num 0 1) sortedBits,Holds.lift ((u 0 1 (by decide)).2.2.2.2 h k)⟩

private def merge (hf : ∀ i, f i < 48) (d : ℕ) (a b : Fact f) : Fact f :=
  ⟨resolve d a.val b.val,Holds.step hf d a.property b.property⟩



/- A finite elimination certificate. Each leaf is taken from the row/column comparisons above or
from a leading-term sum on an extremal layer. `R i` intersects two proved clauses in the i-th
direction and takes the union in the other directions. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private def certificate (hf : ∀ i, f i < 48) (u : Labels X Y f 0) (v' : Labels Y X f 6)
    (h : diff X Y 0 1 0 ≤ diff X Y 0 1 1) (k : diff X Y 0 1 1 ≤ diff X Y 0 1 2) : Fact f :=
  let R := merge hf
  let h0 := cmpFact u v' 2 3 1 3 0 (by decide) (by decide)
  let h1 := cmpFact v' u 0 3 2 3 0 (by decide) (by decide)
  let h2 := cmpFact v' u 0 3 1 2 0 (by decide) (by decide)
  let h3 := cmpFact u v' 1 2 0 2 0 (by decide) (by decide)
  let h4 := cmpFact u v' 0 2 1 3 0 (by decide) (by decide)
  let h5 := cmpFact u v' 0 2 0 2 2 (by decide) (by decide)
  let h6 := cmpFact v' u 0 3 2 3 1 (by decide) (by decide)
  let h7 := cmpFact v' u 0 2 2 3 1 (by decide) (by decide)
  let h8 := cmpFact v' u 0 1 2 3 1 (by decide) (by decide)
  let h9 := cmpFact u v' 1 2 0 1 0 (by decide) (by decide)
  let h10 := cmpFact u v' 0 2 0 1 0 (by decide) (by decide)
  let h11 := cmpFact u v' 2 3 1 2 0 (by decide) (by decide)
  let h12 := cmpFact v' u 1 2 0 3 0 (by decide) (by decide)
  let h13 := cmpFact v' u 0 2 0 3 0 (by decide) (by decide)
  let h14 := jointFact u 2 0 1 (by decide) (by decide) (by decide) (by decide)
  let h15 := cmpFact v' u 0 3 1 3 1 (by decide) (by decide)
  let h16 := cmpFact u v' 0 3 0 3 1 (by decide) (by decide)
  let h17 := cmpFact v' u 2 3 1 3 0 (by decide) (by decide)
  let h18 := cmpFact v' u 0 3 1 3 0 (by decide) (by decide)
  let h19 := cmpFact u v' 0 3 2 3 1 (by decide) (by decide)
  let h20 := cmpFact u v' 0 3 0 3 0 (by decide) (by decide)
  let h21 := cmpFact v' u 2 3 1 2 0 (by decide) (by decide)
  let h22 := cmpFact v' u 1 3 1 2 0 (by decide) (by decide)
  let h23 := cmpFact u v' 0 2 2 3 1 (by decide) (by decide)
  let h24 := cmpFact v' u 1 3 0 2 0 (by decide) (by decide)
  let h25 := cmpFact u v' 0 3 1 3 0 (by decide) (by decide)
  let h26 := cmpFact u v' 2 3 0 1 0 (by decide) (by decide)
  let h27 := cmpFact v' u 0 1 1 3 1 (by decide) (by decide)
  let h28 := cmpFact v' u 0 2 0 3 1 (by decide) (by decide)
  let h29 := cmpFact v' u 0 1 0 3 1 (by decide) (by decide)
  let h30 := cmpFact v' u 0 1 1 2 0 (by decide) (by decide)
  let h31 := cmpFact v' u 0 1 0 2 0 (by decide) (by decide)
  let h32 := cmpFact v' u 1 2 2 3 1 (by decide) (by decide)
  let h33 := cmpFact u v' 2 3 0 2 0 (by decide) (by decide)
  let h34 := cmpFact v' u 0 2 0 2 0 (by decide) (by decide)
  let h35 := minusFact v' u 2 0 1 2 0 1 (by decide) (by decide)
  let h36 := cmpFact v' u 1 3 2 3 1 (by decide) (by decide)
  let h37 := cmpFact u v' 2 3 0 3 0 (by decide) (by decide)
  let h38 := cmpFact u v' 0 3 0 2 0 (by decide) (by decide)
  let h39 := cmpFact v' u 0 1 2 3 0 (by decide) (by decide)
  let h40 := cmpFact v' u 1 2 0 3 1 (by decide) (by decide)
  let h41 := minusFact u v' 0 2 1 0 2 1 (by decide) (by decide)
  let h42 := cmpFact u v' 1 3 0 2 1 (by decide) (by decide)
  let h43 := cmpFact u v' 0 3 1 2 0 (by decide) (by decide)
  let h44 := cmpFact v' u 2 3 0 2 1 (by decide) (by decide)
  let h45 := cmpFact v' u 2 3 0 2 0 (by decide) (by decide)
  let h46 := plusFact u v' 2 0 1 2 0 1 (by decide) (by decide)
  let h47 := crossFact u 0 0 3 1 2 (by decide) (by decide) (by decide)
  let h48 := crossFact u 0 0 2 1 2 (by decide) (by decide) (by decide)
  let h49 := cmpFact v' u 1 2 2 3 0 (by decide) (by decide)
  let h50 := cmpFact u v' 1 3 0 2 0 (by decide) (by decide)
  let h51 := cmpFact u v' 1 2 0 2 1 (by decide) (by decide)
  let h52 := cmpFact v' u 2 3 2 3 0 (by decide) (by decide)
  let h53 := cmpFact u v' 1 3 0 3 1 (by decide) (by decide)
  let h54 := cmpFact u v' 1 2 0 3 0 (by decide) (by decide)
  let h55 := cmpFact u v' 0 2 0 3 0 (by decide) (by decide)
  let h56 := cmpFact v' u 0 3 0 2 0 (by decide) (by decide)
  let h57 := minusFact u v' 1 2 0 1 2 0 (by decide) (by decide)
  let h58 := cmpFact v' u 0 2 1 3 1 (by decide) (by decide)
  let h59 := cmpFact u v' 0 3 0 2 2 (by decide) (by decide)
  let h60 := cmpFact u v' 1 2 2 3 0 (by decide) (by decide)
  let h61 := cmpFact u v' 0 2 0 2 1 (by decide) (by decide)
  let h62 := crossFact u 1 1 3 2 0 (by decide) (by decide) (by decide)
  let h63 := crossFact u 1 0 2 1 2 (by decide) (by decide) (by decide)
  let h64 := cmpFact v' u 2 3 2 3 2 (by decide) (by decide)
  let h65 := jointFact v' 2 0 1 (by decide) (by decide) (by decide) (by decide)
  let h66 := cmpFact v' u 0 3 0 3 1 (by decide) (by decide)
  let h67 := cmpFact v' u 2 3 0 3 1 (by decide) (by decide)
  let h68 := cmpFact u v' 0 2 1 2 0 (by decide) (by decide)
  let h69 := cmpFact u v' 1 3 1 3 1 (by decide) (by decide)
  let h70 := cmpFact u v' 1 3 0 1 1 (by decide) (by decide)
  let h71 := cmpFact u v' 1 3 0 1 0 (by decide) (by decide)
  let h72 := cmpFact u v' 0 3 0 1 1 (by decide) (by decide)
  let h73 := cmpFact u v' 0 3 0 1 0 (by decide) (by decide)
  let h74 := cmpFact v' u 1 3 2 3 0 (by decide) (by decide)
  let h75 := minusFact u v' 1 2 0 0 2 1 (by decide) (by decide)
  let h76 := cmpFact v' u 0 2 1 2 0 (by decide) (by decide)
  let h77 := crossFact u 1 0 3 1 2 (by decide) (by decide) (by decide)
  let h78 := cmpFact v' u 2 3 0 3 0 (by decide) (by decide)
  let h79 := cmpFact v' u 0 2 1 2 2 (by decide) (by decide)
  let h80 := cmpFact u v' 1 3 0 3 0 (by decide) (by decide)
  let h81 := cmpFact v' u 1 3 0 3 0 (by decide) (by decide)
  let h82 := minusFact u v' 0 2 1 1 2 0 (by decide) (by decide)
  let h83 := cmpFact v' u 1 2 1 3 1 (by decide) (by decide)
  let h84 := cmpFact u v' 0 3 1 2 2 (by decide) (by decide)
  let h85 := cmpFact u v' 0 2 1 2 1 (by decide) (by decide)
  let h86 := crossFact u 0 1 3 2 0 (by decide) (by decide) (by decide)
  let h87 := cmpFact v' u 0 3 0 3 0 (by decide) (by decide)
  let h88 := cmpFact u v' 1 3 2 3 0 (by decide) (by decide)
  let h89 := rankFact u v' 1 0 2 1 2 (by decide) (by decide) (by decide)
  let h90 := cmpFact v' u 1 2 2 3 2 (by decide) (by decide)
  let h91 := cmpFact u v' 0 3 1 3 1 (by decide) (by decide)
  let h92 := cmpFact v' u 0 1 1 3 0 (by decide) (by decide)
  let h93 := cmpFact v' u 0 1 0 3 0 (by decide) (by decide)
  let h94 := rankFact u v' 2 2 3 0 1 (by decide) (by decide) (by decide)
  let h95 := crossFact u 2 2 3 0 1 (by decide) (by decide) (by decide)
  let h96 := rankFact u v' 2 2 1 0 1 (by decide) (by decide) (by decide)
  let h97 := rankFact u v' 2 2 0 0 1 (by decide) (by decide) (by decide)
  let h98 := crossFact u 2 1 0 2 0 (by decide) (by decide) (by decide)
  let h99 := crossFact u 2 0 1 1 2 (by decide) (by decide) (by decide)
  let h100 := cmpFact u v' 1 2 1 3 1 (by decide) (by decide)
  let h101 := cmpFact u v' 1 2 0 3 1 (by decide) (by decide)
  let h102 := cmpFact u v' 1 2 0 1 1 (by decide) (by decide)
  let h103 := cmpFact u v' 0 2 1 3 1 (by decide) (by decide)
  let h104 := cmpFact u v' 0 2 0 3 1 (by decide) (by decide)
  let h105 := cmpFact u v' 0 2 0 1 1 (by decide) (by decide)
  let h106 := cmpFact v' u 2 3 0 1 1 (by decide) (by decide)
  let h107 := cmpFact u v' 0 1 1 3 1 (by decide) (by decide)
  let h108 := cmpFact v' u 0 3 0 1 0 (by decide) (by decide)
  let h109 := cmpFact u v' 0 1 1 2 0 (by decide) (by decide)
  let h110 := cmpFact v' u 0 1 0 1 0 (by decide) (by decide)
  let h111 := twiceFact u v' 2 1 0 0 1 2 0 1 (by decide) (by decide) (by decide)
  let h112 := cmpFact v' u 0 2 1 2 1 (by decide) (by decide)
  let h113 := rankFact u v' 0 1 2 2 0 (by decide) (by decide) (by decide)
  let h114 := cmpFact u v' 1 3 0 3 2 (by decide) (by decide)
  let h115 := cmpFact v' u 0 2 2 3 0 (by decide) (by decide)
  let h116 := crossFact u 2 0 2 1 2 (by decide) (by decide) (by decide)
  let h117 := rankFact u v' 0 0 1 1 2 (by decide) (by decide) (by decide)
  let h118 := cmpFact v' u 2 3 0 3 2 (by decide) (by decide)
  let h119 := cmpFact v' u 2 3 2 3 1 (by decide) (by decide)
  let h120 := cmpFact v' u 1 3 1 3 0 (by decide) (by decide)
  let h121 := cmpFact u v' 2 3 0 3 1 (by decide) (by decide)
  let h122 := cmpFact v' u 1 3 0 3 1 (by decide) (by decide)
  let h123 := rankFact v' u 2 1 0 2 0 (by decide) (by decide) (by decide)
  let h124 := cmpFact u v' 0 3 2 3 0 (by decide) (by decide)
  let h125 := cmpFact u v' 2 3 2 3 0 (by decide) (by decide)
  let h126 := twiceFact u v' 1 2 0 1 0 2 0 2 (by decide) (by decide) (by decide)
  let h127 := cmpFact v' u 0 2 0 2 1 (by decide) (by decide)
  let h128 := crossFact v' 1 1 0 2 0 (by decide) (by decide) (by decide)
  let h129 := rankFact u v' 0 0 2 1 2 (by decide) (by decide) (by decide)
  let h130 := cmpFact v' u 2 3 0 2 2 (by decide) (by decide)
  let h131 := cmpFact u v' 2 3 2 3 1 (by decide) (by decide)
  let h132 := cmpFact u v' 1 3 1 3 2 (by decide) (by decide)
  let h133 := cmpFact u v' 1 3 1 2 1 (by decide) (by decide)
  let h134 := cmpFact u v' 1 3 1 2 0 (by decide) (by decide)
  let h135 := cmpFact u v' 0 3 1 2 1 (by decide) (by decide)
  let h136 := cmpFact u v' 1 2 1 2 0 (by decide) (by decide)
  let h137 := cmpFact v' u 0 3 0 3 2 (by decide) (by decide)
  let h138 := cmpFact v' u 0 2 0 2 2 (by decide) (by decide)
  let h139 := crossFact v' 2 0 3 1 2 (by decide) (by decide) (by decide)
  let h140 := rankFact v' u 2 0 0 1 2 (by decide) (by decide) (by decide)
  let h141 := cmpFact v' u 1 2 0 2 0 (by decide) (by decide)
  let h142 := cmpFact u v' 0 3 0 1 2 (by decide) (by decide)
  let h143 := cmpFact v' u 0 1 0 2 2 (by decide) (by decide)
  let h144 := minusFact u v' 1 2 0 1 0 2 (by decide) (by decide)
  let h145 := cmpFact u v' 0 3 0 2 1 (by decide) (by decide)
  let h146 := minusFact u v' 2 1 0 0 1 2 (by decide) (by decide)
  let h147 := crossFact u 2 0 3 1 2 (by decide) (by decide) (by decide)
  let h148 := cmpFact v' u 0 1 1 2 2 (by decide) (by decide)
  let h149 := rankFact v' u 2 0 1 1 2 (by decide) (by decide) (by decide)
  let h150 := crossFact v' 2 0 2 1 2 (by decide) (by decide) (by decide)
  let h151 := crossFact v' 2 0 1 1 2 (by decide) (by decide) (by decide)
  let h152 := twiceFact u v' 1 2 0 0 1 2 0 2 (by decide) (by decide) (by decide)
  let h153 := cmpFact v' u 0 1 1 2 1 (by decide) (by decide)
  let h154 := rankFact u v' 0 1 1 2 0 (by decide) (by decide) (by decide)
  let h155 := cmpFact u v' 0 2 0 2 0 (by decide) (by decide)
  let h156 := cmpFact v' u 1 3 0 3 2 (by decide) (by decide)
  let h157 := cmpFact u v' 1 2 2 3 1 (by decide) (by decide)
  let h158 := rankFact u v' 2 0 3 1 2 (by decide) (by decide) (by decide)
  let h159 := rankFact v' u 2 2 0 0 1 (by decide) (by decide) (by decide)
  let h160 := crossFact u 2 1 3 2 0 (by decide) (by decide) (by decide)
  let h161 := twiceFact u v' 2 1 0 1 0 2 0 1 (by decide) (by decide) (by decide)
  let h162 := rankFact v' u 1 1 2 2 0 (by decide) (by decide) (by decide)
  let h163 := cmpFact u v' 0 3 1 3 2 (by decide) (by decide)
  let h164 := cmpFact v' u 1 3 0 2 2 (by decide) (by decide)
  let h165 := cmpFact u v' 2 3 1 3 1 (by decide) (by decide)
  let h166 := cmpFact u v' 1 3 1 3 0 (by decide) (by decide)
  let h167 := cmpFact v' u 0 1 0 2 1 (by decide) (by decide)
  let h168 := cmpFact u v' 1 3 2 3 2 (by decide) (by decide)
  let h169 := cmpFact v' u 1 2 1 3 0 (by decide) (by decide)
  let h170 := cmpFact v' u 1 2 1 2 0 (by decide) (by decide)
  let h171 := minusFact u v' 2 1 0 1 0 2 (by decide) (by decide)
  let h172 := minusFact u v' 1 2 0 0 1 2 (by decide) (by decide)
  let h173 := cmpFact u v' 2 3 1 2 1 (by decide) (by decide)
  let h174 := cmpFact u v' 1 2 1 2 1 (by decide) (by decide)
  let h175 := cmpFact v' u 1 3 0 1 1 (by decide) (by decide)
  let h176 := cmpFact v' u 1 3 0 1 0 (by decide) (by decide)
  let h177 := cmpFact v' u 1 2 0 1 0 (by decide) (by decide)
  let h178 := cmpFact u v' 0 1 0 1 0 (by decide) (by decide)
  let h179 := rankFact v' u 0 0 2 1 2 (by decide) (by decide) (by decide)
  let h180 := cmpFact u v' 0 2 2 3 0 (by decide) (by decide)
  let h181 := minusFact v' u 2 0 1 2 1 0 (by decide) (by decide)
  let h182 := rankFact v' u 1 0 2 1 2 (by decide) (by decide) (by decide)
  let h183 := cmpFact v' u 1 2 0 2 1 (by decide) (by decide)
  let h184 := cmpFact u v' 2 3 1 3 2 (by decide) (by decide)
  let h185 := cmpFact v' u 1 3 1 3 1 (by decide) (by decide)
  let h186 := cmpFact u v' 1 2 1 3 2 (by decide) (by decide)
  let h187 := minusFact v' u 2 1 0 2 1 0 (by decide) (by decide)
  let h188 := cmpFact u v' 1 2 1 3 0 (by decide) (by decide)
  let h189 := rankFact v' u 1 2 0 0 1 (by decide) (by decide) (by decide)
  let h190 := rankFact v' u 0 2 1 0 1 (by decide) (by decide) (by decide)
  let h191 := crossFact v' 0 0 2 1 2 (by decide) (by decide) (by decide)
  let h192 := cmpFact u v' 0 3 0 3 2 (by decide) (by decide)
  let h193 := twiceFact u v' 1 0 2 1 0 2 2 0 (by decide) (by decide) (by decide)
  let h194 := rankFact u v' 2 0 1 1 2 (by decide) (by decide) (by decide)
  let h195 := rankFact u v' 2 0 0 1 2 (by decide) (by decide) (by decide)
  let h196 := cmpFact u v' 0 3 2 3 2 (by decide) (by decide)
  let h197 := twiceFact u v' 0 1 2 0 1 2 2 1 (by decide) (by decide) (by decide)
  let h198 := rankFact u v' 2 1 0 2 0 (by decide) (by decide) (by decide)
  let h199 := cmpFact v' u 2 3 1 3 2 (by decide) (by decide)
  let h200 := crossFact v' 2 2 3 0 1 (by decide) (by decide) (by decide)
  let h201 := cmpFact v' u 1 2 0 2 2 (by decide) (by decide)
  let h202 := minusFact u v' 0 1 2 0 1 2 (by decide) (by decide)
  let h203 := minusFact u v' 1 0 2 1 0 2 (by decide) (by decide)
  let h204 := cmpFact u v' 1 3 2 3 1 (by decide) (by decide)
  let h205 := cmpFact v' u 1 3 1 2 2 (by decide) (by decide)
  let h206 := cmpFact v' u 1 2 1 2 2 (by decide) (by decide)
  let h207 := rankFact v' u 2 2 1 0 1 (by decide) (by decide) (by decide)
  let h208 := crossFact v' 2 1 0 2 0 (by decide) (by decide) (by decide)
  let h209 := twiceFact u v' 0 1 2 1 0 2 2 1 (by decide) (by decide) (by decide)
  let h210 := crossFact v' 1 0 2 1 2 (by decide) (by decide) (by decide)
  let h211 := twiceFact u v' 1 0 2 0 1 2 2 0 (by decide) (by decide) (by decide)
  let h212 := cmpFact v' u 0 3 1 2 2 (by decide) (by decide)
  let h213 := cmpFact v' u 1 2 1 2 1 (by decide) (by decide)
  let h214 := rankFact u v' 2 1 1 2 0 (by decide) (by decide) (by decide)
  let h215 := minusFact u v' 1 0 2 0 1 2 (by decide) (by decide)
  let h216 := minusFact u v' 0 1 2 1 0 2 (by decide) (by decide)
  let h217 := cmpFact u v' 2 3 0 1 1 (by decide) (by decide)
  let h218 := cmpFact u v' 0 1 2 3 1 (by decide) (by decide)
  let h219 := cmpFact u v' 0 1 1 3 0 (by decide) (by decide)
  let h220 := cmpFact u v' 0 1 0 3 0 (by decide) (by decide)
  let h221 := cmpFact u v' 0 2 0 1 2 (by decide) (by decide)
  let h222 := cmpFact v' u 1 3 1 3 2 (by decide) (by decide)
  let h223 := jointFact u 0 0 1 (by decide) (by decide) (by decide) (by decide)
  let h224 := minusFact v' u 2 0 1 0 1 2 (by decide) (by decide)
  let h225 := minusFact u v' 1 0 2 1 2 0 (by decide) (by decide)
  let h226 := cmpFact v' u 0 3 1 2 1 (by decide) (by decide)
  let h227 := minusFact u v' 2 0 1 0 2 1 (by decide) (by decide)
  let h228 := cmpFact v' u 0 3 2 3 2 (by decide) (by decide)
  let h229 := jointFact v' 2 1 2 (by decide) (by decide) (by decide) (by decide)
  let h230 := cmpFact v' u 0 2 2 3 2 (by decide) (by decide)
  let h231 := minusFact u v' 2 0 1 1 2 0 (by decide) (by decide)
  let h232 := minusFact u v' 1 0 2 0 2 1 (by decide) (by decide)
  let h233 := rankFact u v' 0 2 1 0 1 (by decide) (by decide) (by decide)
  let h234 := crossFact u 0 2 3 0 1 (by decide) (by decide) (by decide)
  let h235 := rankFact u v' 0 2 3 0 1 (by decide) (by decide) (by decide)
  let h236 := rankFact u v' 0 2 2 0 1 (by decide) (by decide) (by decide)
  let h237 := crossFact u 0 1 0 2 0 (by decide) (by decide) (by decide)
  let h238 := crossFact u 0 0 1 1 2 (by decide) (by decide) (by decide)
  let h239 := plusFact u v' 1 0 2 1 0 2 (by decide) (by decide)
  let h240 := plusFact u v' 0 1 2 0 1 2 (by decide) (by decide)
  let h241 := crossFact v' 0 0 3 1 2 (by decide) (by decide) (by decide)
  let h242 := cmpFact u v' 2 3 0 2 1 (by decide) (by decide)
  let h243 := crossFact v' 1 0 3 1 2 (by decide) (by decide) (by decide)
  let h244 := cmpFact v' u 0 2 1 3 0 (by decide) (by decide)
  let h245 := cmpFact v' u 0 3 0 2 2 (by decide) (by decide)
  let h246 := cmpFact u v' 0 2 1 2 2 (by decide) (by decide)
  let h247 := crossFact v' 0 1 3 2 0 (by decide) (by decide) (by decide)
  let h248 := cmpFact u v' 2 3 2 3 2 (by decide) (by decide)
  let h249 := cmpFact u v' 1 2 2 3 2 (by decide) (by decide)
  let h250 := crossFact v' 1 1 3 2 0 (by decide) (by decide) (by decide)
  let h251 := cmpFact v' u 0 3 0 2 1 (by decide) (by decide)
  let h252 := plusFact v' u 2 0 1 2 0 1 (by decide) (by decide)
  let h253 := minusFact u v' 2 1 0 2 1 0 (by decide) (by decide)
  let h254 := jointFact u 1 0 2 (by decide) (by decide) (by decide) (by decide)
  let h255 := minusFact u v' 2 0 1 2 0 1 (by decide) (by decide)
  let h256 := cmpFact v' u 2 3 1 3 1 (by decide) (by decide)
  let h257 := plusFact u v' 0 1 2 1 0 2 (by decide) (by decide)
  let h258 := plusFact u v' 1 0 2 0 1 2 (by decide) (by decide)
  let h259 := jointFact u 1 1 2 (by decide) (by decide) (by decide) (by decide)
  let h260 := minusFact u v' 2 0 1 2 1 0 (by decide) (by decide)
  let h261 := minusFact u v' 2 1 0 2 0 1 (by decide) (by decide)
  let h262 := jointFact v' 0 0 2 (by decide) (by decide) (by decide) (by decide)
  let h263 := cmpFact v' u 0 3 1 3 2 (by decide) (by decide)
  let h264 := jointFact u 0 0 2 (by decide) (by decide) (by decide) (by decide)
  let h265 := cmpFact v' u 1 3 0 2 1 (by decide) (by decide)
  let h266 := twiceFact v' u 2 1 0 0 1 2 0 1 (by decide) (by decide) (by decide)
  let h267 := twiceFact v' u 2 0 1 0 1 2 1 0 (by decide) (by decide) (by decide)
  let h268 := rankFact v' u 1 0 0 1 2 (by decide) (by decide) (by decide)
  let h269 := rankFact v' u 0 0 1 1 2 (by decide) (by decide) (by decide)
  let h270 := plusFact u v' 2 1 0 0 1 2 (by decide) (by decide)
  let h271 := plusFact u v' 1 2 0 1 0 2 (by decide) (by decide)
  let h272 := plusFact v' u 2 0 1 0 1 2 (by decide) (by decide)
  let h273 := crossFact v' 0 1 0 2 0 (by decide) (by decide) (by decide)
  let h274 := crossFact v' 1 2 3 0 1 (by decide) (by decide) (by decide)
  let h275 := cmpFact u v' 2 3 0 3 2 (by decide) (by decide)
  let h276 := crossFact v' 0 2 3 0 1 (by decide) (by decide) (by decide)
  let h277 := rankFact u v' 1 0 0 1 2 (by decide) (by decide) (by decide)
  let h278 := minusFact u v' 0 1 2 2 1 0 (by decide) (by decide)
  let h279 := rankFact u v' 1 1 0 2 0 (by decide) (by decide) (by decide)
  let h280 := cmpFact v' u 1 3 1 2 1 (by decide) (by decide)
  let h281 := rankFact v' u 0 1 3 2 0 (by decide) (by decide) (by decide)
  let h282 := jointFact u 2 1 2 (by decide) (by decide) (by decide) (by decide)
  let h283 := minusFact u v' 0 2 1 2 0 1 (by decide) (by decide)
  let h284 := jointFact v' 1 0 2 (by decide) (by decide) (by decide) (by decide)
  let h285 := cmpFact v' u 1 3 2 3 2 (by decide) (by decide)
  let h286 := jointFact v' 0 0 1 (by decide) (by decide) (by decide) (by decide)
  let h287 := plusFact u v' 0 2 1 2 0 1 (by decide) (by decide)
  let h288 := rankFact u v' 1 1 3 2 0 (by decide) (by decide) (by decide)
  let h289 := plusFact u v' 1 2 0 0 1 2 (by decide) (by decide)
  let h290 := plusFact u v' 2 1 0 1 0 2 (by decide) (by decide)
  let h291 := minusFact u v' 0 2 1 2 1 0 (by decide) (by decide)
  let h292 := jointFact u 2 0 2 (by decide) (by decide) (by decide) (by decide)
  let h293 := cmpFact v' u 2 3 1 2 1 (by decide) (by decide)
  let h294 := minusFact u v' 0 1 2 2 0 1 (by decide) (by decide)
  let h295 := plusFact u v' 0 1 2 2 0 1 (by decide) (by decide)
  let h296 := rankFact u v' 2 1 3 2 0 (by decide) (by decide) (by decide)
  let h297 := twiceFact u v' 1 2 0 0 2 1 0 2 (by decide) (by decide) (by decide)
  let h298 := twiceFact u v' 1 0 2 0 2 1 2 0 (by decide) (by decide) (by decide)
  let h299 := rankFact v' u 0 2 2 0 1 (by decide) (by decide) (by decide)
  let h300 := cmpFact u v' 0 2 1 3 2 (by decide) (by decide)
  let h301 := rankFact v' u 1 2 2 0 1 (by decide) (by decide) (by decide)
  let h302 := minusFact v' u 2 1 0 0 1 2 (by decide) (by decide)
  let h303 := cmpFact v' u 2 3 0 1 0 (by decide) (by decide)
  let h304 := cmpFact v' u 0 3 0 1 2 (by decide) (by decide)
  let h305 := cmpFact v' u 1 2 0 1 2 (by decide) (by decide)
  let h306 := cmpFact u v' 0 1 0 2 0 (by decide) (by decide)
  let h307 := cmpFact v' u 0 1 0 1 2 (by decide) (by decide)
  let h308 := orderFact u h k
  (R 0 (R 6 (R 7 (R 8 (R 9 (R 11 (R 0 (R 0 (R 0 (R 0 (R 0 (R 0 (R 0 (R 0 (R 0 (R 0 (R 6 (R 8 (R 9 (R 10
    (R 11 (R 1 (R 1 (R 1 (R 2 (R 2 (R 2 (R 2 (R 1 (R 7 (R 8 (R 5 (R 11 (R 6 (R 6 (R 6 (R 6 (R 6 (R 1 (R 2
    (R 5 (R 7 (R 9 (R 1 (R 10 (R 2 (R 9 (R 5 h0 h1) h2) h3) h4) h5) h6) h7) h8) h9) h10)
    (R 1 (R 2 (R 3 (R 7 (R 4 (R 5 (R 3 (R 3 (R 3 (R 7 (R 8 (R 5 h11 h7) h12) h13) (R 9 (R 4 h14 h15)
    h16)) (R 9 (R 11 (R 4 h17 h18) h19) h20)) (R 10 (R 1 (R 11 (R 2 h21 h22) h23) h24) h25)) h26) h27)
    h28) h29) h30) h31))
    (R 1 (R 2 (R 3 (R 8 (R 4 (R 5 (R 3 (R 3 (R 3 (R 7 (R 8 (R 5 h32 h33) h12) h13) (R 9 (R 4 h14 h15)
    h16)) (R 9 (R 11 (R 4 h17 h18) h19) h20))
    (R 7 (R 9 (R 5 (R 10 (R 7 (R 1 (R 11 (R 2 h21 h2) h23) h34) h35) h36) h37) h20) h38)) h39) h27) h40)
    h29) h9) h10))
    (R 1 (R 2 (R 3 (R 3 (R 4 (R 4 (R 5 (R 9 (R 9 (R 9 (R 1 (R 2 (R 3 (R 3 (R 4 (R 5 (R 10 (R 11 (R 7 (R 2
    (R 4 (R 8 (R 1 (R 3 (R 3 (R 11 (R 11 (R 7 (R 8 (R 4 h41 h42) h43) h13) h44) h45) h46) h47) h48) h49)
    h50) h51) h34) h52) h36) h37) h53) h16) h20) h54) h55) (R 1 (R 11 (R 2 h21 h2) h23) h56))
    (R 1 (R 2 (R 3 (R 10 (R 4 (R 10 (R 7 (R 2 (R 2 (R 5 (R 11 (R 1 (R 2 (R 4 (R 7 (R 11 (R 3 (R 7 h57
    h58) h59) h60) h61) h62) h63) h48) h64) h36) h22) h51) h34) h65) h15) h25) h66) h54) h55))
    (R 1 (R 2 (R 3 (R 3 (R 4 (R 10 (R 7 (R 2 (R 4 (R 5 (R 11 (R 1 (R 3 (R 4 (R 8 (R 11 (R 8 (R 11 h41
    h67) h43) h45) h68) h62) h47) h48) h64) h36) h69) h51) h34) h65) h53) h16) h20) h54) h55)) h39) h70)
    h71) h72) h73) h9) h10))
    (R 1 (R 2 (R 5 (R 7 (R 10 (R 1 (R 9 (R 2 (R 10 (R 5 h74 h37) h22) h3) h55) h5) h36) h7) h8) h30) h31))
    (R 1 (R 2 (R 3 (R 4 (R 5 (R 9 (R 9 (R 9 (R 1 (R 11 (R 2 h21 h54) h23) h55)
    (R 2 (R 3 (R 10 (R 4 (R 10 (R 1 (R 7 (R 3 (R 11 (R 5 (R 11 (R 1 (R 2 (R 1 (R 3 (R 11 (R 7 (R 7 (R 4
    h75 h50) h38) h76) h44) h77) h63) h48) h34) h52) h0) h78) h59) h79) h4) h65) h80) h81) h20) h2))
    (R 2 (R 3 (R 4 (R 5 (R 10 (R 11 (R 1 (R 7 (R 1 (R 2 (R 4 (R 1 (R 8 (R 11 (R 3 (R 8 h82 h83) h84) h60)
    h85) h63) h86) h48) h34) h79) h4) h64) h0) h6) h18) h87) h2))
    (R 2 (R 3 (R 4 (R 10 (R 7 (R 3 (R 5 (R 11 (R 1 (R 8 (R 2 (R 4 (R 8 (R 3 (R 8 (R 11 h82 h88) h83) h77)
    h89) h86) h48) h90) h34) h52) h36) h91) h79) h65) h18) h87) h2)) h26) h92) h93) h30) h31)) h94) h95)
    h96) h97) h98) h99) h100) h101) h102) h103) h104) h105) h106) h107) h108) h109) h110)
    (R 6 (R 8 (R 9 (R 10 (R 10 (R 11 (R 1 (R 1 (R 2 (R 2 (R 8 (R 8 (R 8 (R 8 (R 8 (R 1 (R 2 (R 3 (R 3 (R
    4 (R 4 (R 5 (R 6 (R 7 (R 5 (R 5 (R 5 (R 5 (R 5 (R 7 (R 9 (R 9 (R 10 (R 1 (R 2 (R 10 (R 3 (R 4 (R 2 (R
    7 (R 6 (R 7 (R 2 (R 6 (R 4 (R 4 h111 h42) h50) h73) h112) h76) h9) h113) h48) h114) h59) h22) h2)
    h34) h74) h6) h1) h115)
    (R 6 (R 9 (R 10 (R 10 (R 11 (R 11 (R 2 (R 9 (R 2 (R 3 (R 3 (R 11 (R 6 (R 1 (R 1 h45 h10) h116) h117)
    h118) h16) h20) h22) h2) h9) h119) h52) h36) h74) h1) h26))
    (R 7 (R 9 (R 10 (R 1 (R 9 (R 1 (R 2 (R 4 (R 10 (R 2 h100 h63) h120) h18) h2) h103) h55) h34) h0)
    h121) h115))
    (R 7 (R 9 (R 9 (R 10 (R 11 (R 1 (R 1 (R 2 (R 3 (R 3 (R 4 (R 4 (R 7 (R 4 (R 7 (R 6 (R 2 (R 6 (R 10 (R
    4 h111 h42) h122) h73) h112) h9) h123) h62) h113) h86) h114) h124) h59) h2) h103) h34) h125) h0) h6)
    h1) h115))
    (R 6 (R 7 (R 9 (R 11 (R 1 (R 11 (R 2 (R 2 (R 3 (R 4 (R 7 (R 6 (R 1 (R 7 (R 6 (R 1 (R 7 (R 3 h126 h93)
    h127) h10) h128) h129) h48) h117) h58) h71) h20) h102) h9) h130) h55) h131) h37) h33) h26))
    (R 6 (R 7 (R 9 (R 10 (R 10 (R 11 (R 2 (R 2 (R 3 (R 4 (R 7 (R 4 (R 11 (R 6 (R 1 (R 7 (R 6 (R 1 (R 7 (R
    3 h126 h93) h127) h10) h128) h129) h48) h117) h88) h132) h58) h71) h20) h102) h9) h52) h36) h74) h37)
    h33) h26)) h7) h8) h32) h133) h134) h135) h43) h136) h68)
    (R 1 (R 3 (R 4 (R 1 (R 9 (R 6 (R 7 (R 3 (R 9 (R 4 h18 h71) h137) h59) h138) h31) h139) h140) h134)
    h43) h141))
    (R 1 (R 3 (R 4 (R 1 (R 9 (R 6 (R 7 (R 3 (R 9 (R 4 h18 h50) h137) h142) h34) h143) h139) h140) h83)
    h40) h68))
    (R 1 (R 2 (R 3 (R 3 (R 4 (R 5 (R 6 (R 7 (R 1 (R 9 (R 2 (R 7 (R 11 (R 6 (R 2 (R 10 (R 2 (R 5 (R 3 (R 1
    (R 1 (R 2 (R 1 (R 7 (R 3 (R 3 (R 11 (R 5 h144 h33) h19) h145) h38) h127)
    (R 9 (R 2 (R 10 (R 4 (R 10 (R 5 (R 6 h9 h146) h0) h120) h18) h100) h2) h55)) h63) h103) h31) h147)
    h6) h21) h22) h51) h148) h130) h34) h149) h139) h140) h150) h151) h49) h134) h135) h43) h136) h68))
    (R 1 (R 2 (R 3 (R 4 (R 5 (R 6 (R 7 (R 5 (R 5 (R 5 (R 5 (R 5 (R 6 (R 9 (R 9 (R 11 (R 1 (R 2 (R 11 (R 3
    (R 7 (R 4 (R 2 (R 6 (R 6 (R 2 (R 7 (R 4 (R 4 h152 h70) h71) h3) h153) h30) h154) h48) h114) h38)
    h142) h21) h2) h31) h52) h6) h1) h39)
    (R 7 (R 9 (R 10 (R 10 (R 2 (R 2 (R 9 (R 2 (R 3 (R 3 (R 10 (R 7 (R 1 (R 1 h24 h155) h63) h129) h156)
    h16) h20) h22) h2) h51) h3) h36) h74) h1) h33))
    (R 6 (R 9 (R 11 (R 1 (R 9 (R 2 (R 4 (R 11 (R 2 h157 h158) h17) h18) h2) h55) h31) h125) h121) h39))
    (R 6 (R 9 (R 9 (R 10 (R 11 (R 1 (R 1 (R 3 (R 7 (R 3 (R 11 (R 4 (R 6 (R 4 (R 4 (R 6 (R 2 (R 7 (R 4
    h152 h70) h3) h153) h159) h160) h86) h154) h114) h67) h25) h38) h142) h4) h31) h125) h0) h6) h1) h39))
    (R 6 (R 7 (R 9 (R 10 (R 1 (R 10 (R 2 (R 2 (R 2 (R 3 (R 3 (R 1 (R 7 (R 7 (R 1 (R 6 (R 3 h161 h13) h93)
    h155) h162) h129) h48) h163) h20) h22) h51) h3) h164) h55) h165) h37) h33) h26))
    (R 6 (R 7 (R 9 (R 10 (R 10 (R 11 (R 11 (R 1 (R 2 (R 2 (R 2 (R 3 (R 4 (R 4 (R 6 (R 1 (R 7 (R 7 (R 6 (R
    1 (R 3 (R 6 (R 10 h161 h166) h27) h13) h155) h167) h162) h129) h48) h117) h168) h50) h20) h22) h51)
    h3) h55) h119) h52) h36) h74) h37) h33) h26)) h7) h8) h32) h169) h12) h170) h141))
    (R 1 (R 2 (R 3 (R 4 (R 5 (R 5 (R 6 (R 1 (R 9 (R 2 (R 6 (R 10 (R 2 (R 7 (R 2 (R 11 (R 5 (R 3 (R 1 (R 1
    (R 2 (R 1 (R 6 (R 3 (R 3 (R 10 (R 5 h171 h26) h91) h72) h73) h167)
    (R 6 (R 9 (R 2 (R 11 (R 3 (R 7 (R 4 (R 11 (R 5 h172 h125) h17) h18) h38) h142) h157) h2) h55) h105))
    h116) h23) h34) h77) h6) h21) h22) h79) h102) h164) h31) h149) h139) h140) h151) h173) h11) h169)
    h12) h170) h141)) h101) h174) h104) h85) h106) h175) h176) h108) h177) h178))
    (R 6 (R 8 (R 9 (R 10 (R 1 (R 2 (R 2 (R 1 (R 7 (R 8 (R 5 (R 11 (R 6 (R 6 (R 3 (R 4 (R 6 (R 6 (R 6 (R 1
    (R 2 (R 11 (R 1 (R 1 (R 8 (R 9 (R 2 h2 h136) h55) h179) h23) h180) h21) h153) h31)
    (R 1 (R 2 (R 3 (R 7 (R 5 (R 3 (R 3 (R 3 (R 7 (R 8 (R 5 h11 h7) h12) h13)
    (R 8 (R 9 (R 10 (R 10 (R 8 (R 1 h4 h141) h181) h65) h81) h16) h43)) (R 9 (R 11 (R 4 h17 h18) h19)
    h20)) (R 10 (R 1 (R 11 (R 2 h21 h22) h23) h24) h25)) h26) h28) h73) h30) h31))
    (R 1 (R 8 (R 11 (R 2 (R 2 (R 8 (R 1 (R 9 h2 h55) h141) h182) h21) h9) h23) h183) h167))
    (R 1 (R 2 (R 4 (R 8 (R 5 (R 4 (R 4 (R 4 (R 10 (R 10 (R 11 (R 5 (R 5 (R 11 (R 1 (R 1 h23 h103) h4)
    h131) h125) h184) h17) h185) h120) (R 7 (R 8 (R 5 h32 h33) h134) h50))
    (R 8 (R 9 (R 10 (R 10 (R 8 (R 2 (R 2 h186 h174) h136) h187) h65) h69) h53) h169))
    (R 10 (R 10 (R 1 (R 1 (R 11 (R 2 h21 h188) h23) h103) h4) h185) h120)) h39) h83) h27) h9) h10)) h71)
    h142) h189) h190) h94) h95) h96) h97) h98) h99) h101) h104) h176) h108) h109) h178))
    (R 6 (R 8 (R 9 (R 10 (R 11 (R 1 (R 1 (R 2 (R 2 (R 6 (R 6 (R 6 (R 6 (R 6 (R 1 (R 2 (R 3 (R 3 (R 4 (R 4
    (R 5 (R 7 (R 8 (R 5 (R 5 (R 5 (R 5 (R 5 (R 7 (R 8 (R 9 (R 9 (R 11 (R 3 (R 8 (R 3 (R 3 (R 7 h38 h191)
    h19) h192) h43) h59) h131) h6) h1) h49) h115)
    (R 7 (R 8 (R 9 (R 11 (R 11 (R 1 (R 2 (R 2 (R 3 (R 4 (R 1 (R 7 (R 8 (R 7 (R 1 (R 8 (R 9 (R 3 (R 7 h193
    h58) h12) h56) h85) h68) h127) h194) h195) h116) h134) h196) h174) h136) h45) h119) h52) h1) h11)
    h33))
    (R 7 (R 8 (R 10 (R 11 (R 1 (R 3 (R 8 (R 4 (R 2 (R 2 (R 7 (R 7 (R 2 (R 8 (R 10 (R 4 (R 4 h197 h42)
    h50) h100) h136) h112) h76) h198) h116) h89) h88) h43) h59) h34) h125) h165) h49) h115))
    (R 7 (R 9 (R 9 (R 10 (R 11 (R 1 (R 3 (R 8 (R 3 (R 10 (R 4 (R 4 (R 4 (R 7 (R 7 (R 2 (R 8 (R 4 h197
    h42) h136) h112) h123) h198) h160) h62) h88) h25) h192) h43) h59) h56) h125) h74) h6) h1) h115))
    (R 8 (R 9 (R 11 (R 2 (R 2 (R 2 (R 11 (R 3 (R 1 (R 8 (R 1 (R 9 h87 h104) h68) h194) h48) h78) h60)
    h101) h174) h136) h131) h37) h11))
    (R 7 (R 8 (R 9 (R 10 (R 11 (R 11 (R 1 (R 2 (R 2 (R 2 (R 3 (R 4 (R 4 (R 7 (R 1 (R 8 (R 8 (R 7 (R 1 (R
    3 (R 7 (R 9 h193 h15) h58) h12) h68) h127) h182) h194) h116) h129) h166) h134) h196) h101) h174)
    h136) h45) h119) h52) h0) h37) h11) h33)) h32) h7) h8) h70) h71) h72) h73) h9) h10)
    (R 1 (R 3 (R 7 (R 4 (R 1 (R 11 (R 7 (R 8 (R 3 (R 11 (R 4 h199 h134) h78) h13) h141) h138) h200) h159)
    h71) h28) h29) h31))
    (R 1 (R 3 (R 8 (R 4 (R 1 (R 11 (R 7 (R 8 (R 3 (R 11 (R 4 h199 h50) h78) h12) h201) h34) h200) h159)
    h27) h40) h29) h10))
    (R 1 (R 2 (R 3 (R 4 (R 4 (R 5 (R 8 (R 7 (R 1 (R 2 (R 11 (R 7 (R 9 (R 2 (R 8 (R 10 (R 4 (R 5 (R 1 (R 1
    (R 4 (R 1 (R 11 (R 2 (R 4 (R 8 (R 10 (R 5 h202 h32) h69) h136) h88) h60) h45) (R 7 (R 3 (R 9 (R 5
    h203 h33) h87) h38) h127)) h62) h24) h141) h119) h204) h205) h206) h51) h56) h34) h200) h207) h159)
    h208) h151) h39) h70) h71) h73) h9) h10))
    (R 1 (R 2 (R 3 (R 4 (R 5 (R 7 (R 8 (R 5 (R 5 (R 5 (R 5 (R 5 (R 7 (R 8 (R 9 (R 9 (R 10 (R 10 (R 11 (R
    1 (R 1 (R 3 (R 3 (R 3 (R 8 h43 h179) h19) h163) h84) h56) h34) h131) h36) h74) h6) h1) h49) h115)
    (R 7 (R 8 (R 10 (R 11 (R 11 (R 2 (R 2 (R 3 (R 4 (R 8 (R 1 (R 7 (R 8 (R 7 (R 1 (R 8 (R 10 (R 3 h209
    h13) h24) h183) h155) h210) h194) h195) h116) h83) h50) h196) h51) h3) h119) h52) h74) h11) h33))
    (R 8 (R 9 (R 11 (R 1 (R 2 (R 3 (R 4 (R 2 (R 8 (R 7 (R 8 (R 2 (R 9 (R 7 (R 4 (R 4 h211 h133) h134)
    h38) h212) h213) h170) h3) h214) h116) h88) h84) h60) h141) h125) h121) h49))
    (R 8 (R 9 (R 9 (R 10 (R 10 (R 11 (R 1 (R 1 (R 2 (R 3 (R 3 (R 4 (R 4 (R 8 (R 4 (R 8 (R 7 (R 2 (R 7 (R
    9 (R 4 h211 h133) h20) h38) h213) h3) h140) h160) h214) h86) h88) h163) h84) h60) h56) h141) h125)
    h36) h74) h6) h1) h49))
    (R 7 (R 9 (R 10 (R 11 (R 2 (R 2 (R 11 (R 3 (R 1 (R 7 (R 1 (R 10 h81 h103) h155) h195) h63) h78) h60)
    h54) h3) h131) h0) h37) h33))
    (R 7 (R 8 (R 9 (R 10 (R 11 (R 11 (R 2 (R 2 (R 3 (R 4 (R 8 (R 4 (R 10 (R 8 (R 1 (R 7 (R 7 (R 1 (R 8 (R
    3 h209 h13) h183) h155) h210) h195) h116) h89) h185) h80) h83) h50) h196) h54) h3) h119) h52) h0)
    h37) h11) h33)) h32) h7) h8) h92) h93) h30) h31))
    (R 1 (R 2 (R 3 (R 4 (R 5 (R 5 (R 8 (R 7 (R 1 (R 2 (R 11 (R 8 (R 10 (R 7 (R 2 (R 9 (R 4 (R 5 (R 1 (R 1
    (R 4 (R 1 (R 11 (R 2 (R 4 (R 7 (R 9 (R 5 h215 h7) h53) h3) h88) h60) h45) (R 8 (R 3 (R 10 (R 5 h216
    h11) h81) h43) h183)) h86) h56) h34) h119) h204) h212) h174) h79) h24) h141) h200) h207) h159) h208)
    h151) h217) h26) h92) h93) h30) h31)) h157) h102) h23) h105) h218) h219) h220) h109) h110))
    (R 8 (R 9 (R 10 (R 11 (R 1 (R 1 (R 1 (R 2 (R 2 (R 2 (R 2 (R 1 (R 7 (R 9 (R 5 (R 6 (R 8 (R 8 (R 8 (R 8
    (R 8 (R 1 (R 2 (R 5 (R 10 (R 6 (R 1 (R 10 (R 2 (R 11 (R 5 h125 h74) h60) h9) h24) h221) h8) h36) h32)
    h136) h68)
    (R 1 (R 2 (R 3 (R 4 (R 5 (R 7 (R 3 (R 3 (R 3 (R 6 (R 7 (R 5 h7 h26) h13) h93)
    (R 9 (R 10 (R 10 (R 4 (R 4 h222 h53) h80) h122) h81) h87)) (R 10 (R 4 h223 h185) h91))
    (R 6 (R 10 (R 10 (R 5 (R 11 (R 6 (R 1 (R 9 (R 2 h188 h101) h56) h31) h224) h125) h184) h122) h81)
    h73)) h28) h11) h83) h40) h170) h141))
    (R 3 (R 4 (R 5 (R 6 (R 3 (R 3 (R 3 (R 6 (R 7 (R 5 h33 h8) h13) h93)
    (R 9 (R 10 (R 10 (R 4 (R 4 h222 h53) h80) h122) h81) h87)) (R 10 (R 4 h223 h185) h91))
    (R 10 (R 10 (R 4 (R 4 (R 6 (R 7 (R 5 h33 h8) h50) h71) h69) h166) h122) h81)) h29) h49) h83) h40))
    (R 1 (R 2 (R 3 (R 3 (R 4 (R 4 (R 5 (R 10 (R 10 (R 10 (R 2 (R 3 (R 4 (R 5 (R 11 (R 11 (R 1 (R 6 (R 9
    (R 1 (R 2 (R 4 (R 1 (R 7 (R 9 (R 9 (R 3 (R 7 h225 h58) h59) h226) h2) h61) h116) h62) h63) h31) h1)
    h148) h45) h119) h52) h0) h69) h91) h188) (R 1 (R 2 h116 h22) h24))
    (R 2 (R 3 (R 11 (R 4 (R 11 (R 1 (R 6 (R 5 (R 1 (R 9 (R 2 (R 1 (R 3 (R 9 (R 6 (R 6 (R 4 h227 h71) h73)
    h30) h55) h147) h116) h63) h228) h31) h119) h148) h45) h229) h185) h124) h122) h188))
    (R 2 (R 3 (R 4 (R 4 (R 11 (R 6 (R 3 (R 5 (R 1 (R 7 (R 9 (R 2 (R 4 (R 7 (R 3 (R 9 (R 7 (R 9 h225 h15)
    h58) h2) h147) h195) h62) h63) h228) h230) h31) h119) h19) h148) h229) h69) h166) h91) h188)) h49)
    h133) h134) h135) h43) h136) h68))
    (R 1 (R 2 (R 5 (R 11 (R 6 (R 1 (R 11 (R 2 (R 10 (R 5 h52 h0) h188) h9) h45) h221) h8) h119) h32)
    h170) h141))
    (R 1 (R 2 (R 3 (R 4 (R 5 (R 10 (R 10 (R 10 (R 1 (R 2 h116 h188) h4)
    (R 1 (R 2 (R 3 (R 11 (R 11 (R 4 (R 6 (R 2 (R 2 (R 4 (R 9 (R 1 (R 2 (R 4 (R 6 (R 9 (R 3 (R 6 (R 9 h231
    h15) h27) h142) h226) h105) h160) h116) h63) h18) h71) h60) h102) h31) h166) h67) h78) h25) h22) h24))
    (R 1 (R 2 (R 3 (R 4 (R 5 (R 6 (R 2 (R 7 (R 9 (R 1 (R 3 (R 2 (R 9 (R 7 (R 7 (R 4 h232 h50) h38) h76)
    h55) h116) h77) h63) h228) h115) h102) h31) h36) h120) h81) h22) h24))
    (R 1 (R 2 (R 3 (R 4 (R 11 (R 6 (R 2 (R 4 (R 1 (R 3 (R 4 (R 7 (R 9 (R 7 (R 9 h232 h20) h38) h55) h155)
    h160) h77) h63) h204) h102) h31) h229) h120) h81) h22) h24)) h11) h169) h12) h170) h141)) h233) h234)
    h235) h236) h237) h238) h157) h100) h174) h23) h103) h85) h218) h107) h220) h177))
    (R 6 (R 8 (R 9 (R 10 (R 11 (R 1 (R 2 (R 2 (R 1 (R 7 (R 8 (R 5 (R 11 (R 6 (R 6 (R 6 (R 6 (R 6 (R 1 (R
    2 (R 3 (R 3 (R 4 (R 4 (R 5 (R 7 (R 8 (R 9 (R 11 (R 1 (R 8 (R 2 (R 3 (R 8 (R 4 (R 9 (R 7 (R 5 (R 7 (R
    9 (R 1 (R 11 (R 3 h239 h66) h23) h34) h1) h115)
    (R 8 (R 10 (R 2 (R 11 (R 4 h240 h166) h21) h174) h0) h11)) h112) h241) h134) h43) h59) h136) h68) h5)
    h131) h6) h32) h7) h8) h70) h71) h72) h73) h9) h10)
    (R 1 (R 2 (R 3 (R 7 (R 4 (R 7 (R 8 (R 5 (R 5 (R 3 (R 3 (R 3 (R 7 (R 8 (R 5 h11 h7) h12) h13)
    (R 8 (R 9 (R 10 (R 4 (R 4 (R 1 (R 9 (R 7 (R 11 (R 5 (R 5 (R 7 (R 8 (R 7 (R 9 (R 1 (R 1 (R 10 (R 5
    h216 h242) h24) h56) h68) h243) h210) h191) h155) h125) h37) h17) h244) h245) h246) h14) h80) h81)
    h87) h43))
    (R 8 (R 9 (R 10 (R 11 (R 4 (R 5 (R 1 (R 7 (R 7 (R 8 (R 10 (R 7 (R 2 (R 9 (R 2 (R 5 h215 h49) h100)
    h212) h112) h210) h247) h191) h155) h244) h246) h248) h17) h19) h25) h20) h43))
    (R 8 (R 10 (R 4 (R 1 (R 9 (R 10 (R 11 (R 5 (R 7 (R 2 (R 2 (R 8 (R 10 (R 7 (R 9 (R 1 (R 7 (R 5 (R 5
    h216 h242) h33) h76) h56) h243) h210) h247) h191) h129) h249) h155) h125) h204) h185) h15) h246) h14)
    h25) h43)) h217) h26) h83) h58) h27) h28) h29) h30) h31))
    (R 1 (R 2 (R 3 (R 8 (R 4 (R 7 (R 8 (R 5 (R 3 (R 3 (R 3 (R 7 (R 8 (R 5 h32 h33) h12) h13)
    (R 7 (R 9 (R 10 (R 4 (R 4 (R 1 (R 8 (R 10 (R 8 (R 11 (R 5 (R 5 (R 7 (R 8 (R 10 (R 1 (R 9 (R 1 (R 5
    h203 h173) h24) h56) h155) h250) h210) h191) h125) h0) h17) h169) h164) h68) h5) h14) h80) h81) h87)
    h38))
    (R 7 (R 9 (R 10 (R 11 (R 4 (R 5 (R 1 (R 8 (R 2 (R 2 (R 7 (R 9 (R 9 (R 1 (R 10 (R 2 (R 5 h202 h115)
    h101) h4) h251) h252) h241) h191) h89) h249) h68) h5) h248) h17) h19) h25) h20) h38))
    (R 7 (R 9 (R 10 (R 4 (R 1 (R 8 (R 10 (R 11 (R 5 (R 2 (R 7 (R 9 (R 10 (R 2 (R 2 (R 5 h202 h1) h101)
    h51) h250) h241) h191) h89) h125) h17) h185) h68) h5) h14) h25) h20) h38)) h39) h83) h58) h27) h40)
    h29) h9) h10))
    (R 1 (R 2 (R 3 (R 3 (R 4 (R 4 (R 5 (R 1 (R 1 (R 1 (R 1 (R 1 (R 1 (R 1 (R 8 (R 11 (R 2 (R 2 h21 h174)
    h136) h23) h141)
    (R 7 (R 8 (R 10 (R 2 (R 2 (R 11 (R 3 (R 8 (R 4 (R 4 (R 11 (R 8 (R 8 (R 8 (R 4 h17 h83) h213) h170)
    h182) h240) h168) h166) h43) h59) h157) h100) h188) h24) h68) h61))
    (R 7 (R 9 (R 2 (R 2 (R 2 h48 h101) h51) h3) h56) h34)) (R 8 (R 11 (R 2 (R 2 h21 h174) h136) h180)
    h141))
    (R 7 (R 8 (R 9 (R 10 (R 11 (R 2 (R 2 (R 3 (R 8 (R 3 (R 10 (R 5 (R 5 (R 5 (R 2 (R 10 (R 7 (R 9 (R 10
    (R 3 (R 3 h20 h13) h253) h36) h1) h33) h188) h89) h254) h202) h125) h25) h192) h43) h59) h21) h101)
    h23) h4) h104) h68) h61))
    (R 7 (R 8 (R 9 (R 10 (R 11 (R 11 (R 2 (R 2 (R 2 (R 3 (R 8 (R 4 (R 4 (R 7 (R 7 (R 3 (R 9 (R 4 (R 4 (R
    5 (R 8 (R 8 (R 11 (R 5 (R 4 (R 4 (R 9 h255 h37) h17) h133) h203) h240) h32) h49) h33) h53) h42) h87)
    h38)
    (R 4 (R 10 (R 11 (R 11 (R 5 (R 5 h202 h119) h115) h256) h17) h69) h58))
    (R 3 (R 4 (R 5 (R 3 (R 9 (R 11 (R 4 h240 h53) h67) h87) (R 9 (R 10 (R 5 h202 h1) h25) h20)) h115)
    h42) h13)) h62) h50) h43) h59) h101) h51) h3) h44) h45) h4) h56) h68) h61))
    (R 7 (R 7 (R 9 (R 3 (R 9 (R 5 (R 5 h203 h37) h33) h87) h38) h104) h127) h34))
    (R 7 (R 8 (R 9 (R 11 (R 3 (R 8 (R 3 (R 5 (R 5 (R 7 h33 h191) h254) h125) h192) h43) h59) h23) h55)
    h68) h155)) h39) h70) h71) h72) h73) h9) h10))
    (R 1 (R 2 (R 3 (R 4 (R 5 (R 7 (R 8 (R 10 (R 11 (R 1 (R 2 (R 8 (R 3 (R 4 (R 7 (R 7 (R 10 (R 5 (R 8 (R
    10 (R 1 (R 11 (R 3 h257 h122) h23) h141) h74) h49)
    (R 7 (R 9 (R 2 (R 11 (R 4 h258 h80) h21) h51) h37) h33)) h247) h38) h155) h50) h84) h213) h3) h246)
    h131) h36) h32) h7) h8) h92) h93) h30) h31))
    (R 1 (R 2 (R 3 (R 4 (R 5 (R 5 (R 1 (R 1 (R 1 (R 1 (R 1 (R 1 (R 1 (R 1 (R 7 (R 11 (R 2 (R 2 h21 h51)
    h3) h23) h34)
    (R 9 (R 2 (R 2 (R 11 (R 4 (R 4 (R 5 (R 7 (R 7 (R 7 h115 h112) h76) h162) h259) h168) h80) h157) h101)
    h54) h56)) (R 7 (R 11 (R 2 (R 2 h21 h51) h3) h180) h34))
    (R 7 (R 8 (R 10 (R 11 (R 2 (R 2 (R 3 (R 3 (R 4 (R 5 (R 2 (R 4 (R 9 (R 7 (R 9 (R 8 (R 11 (R 5 (R 3 (R
    9 h260 h6) h19) h215) h257) h83) h20) h38) h54) h86) h48) h125) h168) h163) h84) h21) h100) h23)
    h103) h85) h155))
    (R 8 (R 8 (R 10 (R 11 (R 3 (R 10 (R 5 (R 5 h216 h125) h11) h81) h43) h23) h24) h183) h141))
    (R 7 (R 8 (R 9 (R 10 (R 10 (R 11 (R 11 (R 2 (R 2 (R 3 (R 4 (R 2 (R 4 (R 7 (R 8 (R 8 (R 3 (R 10 (R 4
    (R 4 (R 5 (R 5 (R 11 (R 4 (R 7 (R 7 (R 10 (R 4 h42 h261) h0) h7) h115) h17) h258) h216) h11) h69)
    h133) h81) h43)
    (R 4 (R 9 (R 11 (R 11 (R 5 (R 5 h215 h119) h49) h256) h17) h53) h83))
    (R 4 (R 5 (R 2 (R 9 (R 11 (R 4 (R 5 h259 h248) h80) h21) h2)
    (R 7 (R 11 (R 5 (R 7 (R 4 (R 9 (R 5 (R 11 h262 h52) h7) h263) h58)
    (R 5 (R 3 (R 3 (R 3 (R 3 (R 9 (R 10 (R 5 h216 h121) h81) h87) (R 10 (R 4 (R 5 h259 h74) h69) h91)) (R
    10 (R 4 (R 5 h259 h264) h69) h81)) (R 11 h257 h19)) (R 9 (R 10 (R 5 h215 h74) h25) h20)) h242)) h33)
    h60) h51)) h49) h133)) h38) h86) h48) h134) h84) h100) h174) h44) h45) h265) h24) h55) h85) h155))
    (R 8 (R 10 (R 2 (R 2 (R 2 h100 h63) h174) h136) h24) h141))
    (R 8 (R 8 (R 10 (R 3 (R 10 (R 5 (R 5 h216 h0) h11) h81) h43) h103) h183) h141))
    (R 8 (R 10 (R 11 (R 3 (R 3 (R 5 (R 5 (R 8 h11 h179) h264) h125) h163) h84) h23) h4) h68)) h217) h26)
    h92) h93) h30) h31)) h94) h95) h96) h97) h98) h99) h102) h105) h106) h219) h220) h109) h110))
    (R 6 (R 8 (R 10 (R 1 (R 6 (R 1 (R 8 (R 8 (R 6 (R 8 (R 6 (R 1 (R 1 (R 3 (R 3 (R 4 (R 4 (R 1 (R 6 (R 8
    (R 10 (R 3 (R 3 (R 10 (R 4 (R 4 h266 h166) h70) h91) h25) h73) h24) h141) h10)
    (R 6 (R 8 (R 10 (R 3 (R 10 (R 3 (R 4 (R 4 h267 h185) h27) h122) h81) h43) h4) h68) h31)) h134) h71)
    h84) h142) h246) h221) h189) h268) h190) h269) h96) h98) h233) h237) h107) h109) h178))
    (R 6 (R 8 (R 9 (R 10 (R 10 (R 11 (R 1 (R 2 (R 2 (R 1 (R 7 (R 9 (R 5 (R 6 (R 8 (R 8 (R 8 (R 8 (R 8 (R
    1 (R 2 (R 3 (R 3 (R 4 (R 4 (R 5 (R 9 (R 6 (R 7 (R 1 (R 2 (R 7 (R 3 (R 4 (R 6 (R 5 (R 6 (R 2 (R 9 (R 4
    h270 h15) h101) h102) h26) (R 7 (R 1 (R 9 (R 3 h271 h20) h56) h34) h115)) h10) h71) h59) h112) h9)
    h5) h7) h8) h121) h32) h133) h134) h135) h43) h136) h68)
    (R 1 (R 2 (R 3 (R 4 (R 5 (R 5 (R 7 (R 6 (R 7 (R 3 (R 3 (R 3 (R 6 (R 7 (R 5 h7 h26) h13) h93)
    (R 6 (R 9 (R 10 (R 10 (R 11 (R 4 (R 5 (R 1 (R 7 (R 11 (R 2 (R 6 (R 10 (R 10 (R 1 (R 11 (R 2 (R 5 h172
    h39) h22) h44) h4) h272) h247) h273) h54) h45) h155) h221) h37) h53) h67) h122) h81) h87) h73))
    (R 6 (R 10 (R 11 (R 4 (R 4 (R 1 (R 7 (R 11 (R 7 (R 9 (R 5 (R 5 (R 6 (R 7 (R 11 (R 1 (R 10 (R 1 (R 5
    h171 h242) h23) h164) h10) h274) h128) h273) h248) h275) h53) h244) h45) h155) h221) h223) h120) h19)
    h91) h73))
    (R 6 (R 10 (R 10 (R 11 (R 4 (R 1 (R 7 (R 11 (R 6 (R 10 (R 11 (R 2 (R 2 (R 5 (R 5 h172 h165) h39) h22)
    h102) h274) h247) h273) h256) h155) h221) h223) h67) h122) h81) h73)) h58) h27) h28) h173) h11) h83)
    h40) h170) h141))
    (R 1 (R 2 (R 3 (R 4 (R 5 (R 6 (R 6 (R 7 (R 3 (R 3 (R 3 (R 6 (R 7 (R 5 h33 h8) h13) h93)
    (R 7 (R 9 (R 10 (R 11 (R 4 (R 4 (R 5 (R 1 (R 6 (R 6 (R 7 (R 11 (R 6 (R 2 (R 10 (R 2 (R 5 h146 h115)
    h21) h22) h153) h128) h276) h273) h10) h92) h5) h37) h53) h80) h67) h122) h87) h38))
    (R 7 (R 10 (R 11 (R 4 (R 4 (R 1 (R 10 (R 6 (R 9 (R 5 (R 5 (R 6 (R 7 (R 6 (R 10 (R 1 (R 1 (R 11 (R 5
    h144 h217) h130) h103) h155) h250) h128) h273) h10) h184) h275) h53) h92) h24) h5) h223) h120) h19)
    h91) h38))
    (R 7 (R 11 (R 4 (R 1 (R 9 (R 10 (R 11 (R 5 (R 6 (R 2 (R 2 (R 7 (R 11 (R 6 (R 10 (R 1 (R 6 (R 5 (R 5
    h144 h217) h26) h30) h103) h250) h128) h276) h273) h277) h54) h10) h275) h256) h185) h53) h5) h223)
    h67) h38)) h58) h27) h29) h49) h83) h40) h136) h68))
    (R 1 (R 2 (R 3 (R 3 (R 4 (R 4 (R 5 (R 1 (R 1 (R 1 (R 1 (R 1 (R 1 (R 1 (R 1 (R 7 (R 9 (R 11 (R 2 (R 2
    (R 10 (R 10 (R 3 (R 3 (R 4 (R 5 (R 5 (R 5 (R 2 (R 6 (R 4 (R 6 (R 7 (R 6 (R 9 (R 3 (R 4 (R 4 (R 10
    h278 h69) h15) h27) h87) h271) h217) h58) h30) h62) h279) h63) h254) h184) h275) h80) h124) h59)
    h280) h22) h101) h54) h45) h56) h61) (R 6 (R 9 (R 2 (R 2 h101 h102) h9) h56) h31))
    (R 7 (R 7 (R 9 (R 9 (R 11 (R 3 (R 3 (R 11 (R 5 (R 5 h144 h6) h33) h19) h124) h38) h23) h251) h56)
    h127) h34))
    (R 7 (R 9 (R 11 (R 3 (R 3 (R 5 (R 5 (R 7 h33 h281) h254) h275) h124) h59) h45) h56) h155))
    (R 10 (R 11 (R 2 (R 4 (R 11 (R 6 (R 6 (R 6 (R 4 (R 5 h282 h39) h71) h153) h30) h274) h88) h132) h22)
    h180) h103))
    (R 6 (R 7 (R 9 (R 10 (R 10 (R 11 (R 2 (R 2 (R 3 (R 4 (R 2 (R 6 (R 4 (R 10 (R 6 (R 7 (R 7 (R 3 (R 11
    (R 4 (R 4 (R 5 (R 10 (R 9 (R 9 (R 2 (R 2 (R 10 (R 3 (R 11 (R 4 (R 4 (R 4 h283 h132) h53) h80) h78)
    h20) h100) h188) h226) h284) h270) h285) h33) h17) h42) h118) h38)
    (R 4 (R 9 (R 10 (R 5 (R 5 h146 h37) h115) h120) h80) h58))
    (R 3 (R 4 (R 5 (R 2 (R 2 (R 2 (R 9 (R 10 (R 4 (R 5 h282 h37) h132) h100) h101)
    (R 6 (R 10 (R 4 (R 6 (R 4 (R 10 (R 5 (R 9 h286 h228) h8) h120) h27)
    (R 4 (R 5 (R 3 (R 3 (R 3 (R 3 (R 9 (R 11 (R 4 h283 h53) h78) h87) (R 11 (R 4 (R 5 h282 h131) h17)
    h19)) (R 11 (R 5 (R 4 h282 h223) h131) h78)) (R 10 h287 h91)) (R 11 (R 4 (R 5 h282 h254) h17) h124))
    h217) h70)) h71) h280) h102))
    (R 6 (R 6 (R 10 (R 4 (R 5 h282 h39) h185) h188) h153) h30)) (R 6 (R 9 (R 4 (R 5 h282 h37) h92) h54)
    h9)) h115) h42) h13)) h73) h288) h62) h279) h63) h50) h59) h21) h51) h180) h265) h24) h55) h61) h10))
    (R 7 (R 7 (R 9 (R 3 (R 3 (R 3 (R 11 (R 5 (R 9 (R 5 h144 h6) h1) h33) h124) h192) h145) h38) h104)
    h127) h34))
    (R 7 (R 7 (R 9 (R 9 (R 11 (R 3 (R 11 (R 5 (R 5 h144 h6) h33) h118) h38) h180) h251) h56) h127) h34))
    (R 7 (R 11 (R 2 (R 2 h116 h21) h51) h180) h34)) h49) h133) h134) h135) h43) h136) h68))
    (R 1 (R 2 (R 3 (R 4 (R 5 (R 9 (R 6 (R 7 (R 1 (R 7 (R 2 (R 3 (R 4 (R 6 (R 5 (R 7 (R 2 (R 9 (R 4 h289
    h15) h101) h51) h33) (R 6 (R 1 (R 9 (R 3 h290 h20) h56) h31) h39)) h153) h50) h142) h3) h155) h221)
    h7) h8) h121) h32) h169) h12) h170) h141))
    (R 1 (R 2 (R 3 (R 4 (R 5 (R 5 (R 1 (R 1 (R 1 (R 1 (R 1 (R 1 (R 6 (R 7 (R 9 (R 10 (R 2 (R 2 (R 2 (R 11
    (R 11 (R 3 (R 7 (R 3 (R 11 (R 5 (R 5 (R 5 (R 2 (R 9 (R 11 (R 3 h87 h291) h125) h37) h158) h292) h172)
    h275) h67) h25) h38) h142) h293) h21) h22) h101) h54) h103) h56) h155) h105) (R 7 (R 9 (R 2 (R 2 h101
    h51) h3) h56) h34))
    (R 6 (R 6 (R 9 (R 9 (R 10 (R 3 (R 3 (R 10 (R 5 (R 5 h171 h6) h26) h91) h25) h73) h103) h251) h56)
    h167) h31))
    (R 6 (R 7 (R 9 (R 10 (R 3 (R 7 (R 3 (R 5 (R 5 (R 6 h26 h273) h292) h275) h25) h38) h142) h24) h56)
    h155) h10))
    (R 11 (R 2 (R 4 (R 7 (R 7 (R 7 (R 4 (R 5 h259 h115) h50) h112) h76) h162) h168) h21) h23))
    (R 6 (R 7 (R 9 (R 10 (R 11 (R 11 (R 2 (R 2 (R 3 (R 7 (R 4 (R 2 (R 11 (R 4 (R 7 (R 6 (R 6 (R 3 (R 10
    (R 4 (R 4 (R 5 (R 7 (R 7 (R 9 (R 3 (R 10 (R 4 (R 4 (R 4 h294 h53) h42) h50) h81) h20) h289) h7) h115)
    h26) h120) h70) h156) h73)
    (R 4 (R 9 (R 11 (R 5 (R 5 h172 h37) h39) h17) h80) h27))
    (R 4 (R 5 (R 2 (R 2 (R 2 (R 9 (R 11 (R 4 (R 5 h259 h37) h168) h157) h101)
    (R 7 (R 11 (R 4 (R 7 (R 4 (R 11 (R 5 (R 9 h262 h228) h7) h17) h58)
    (R 4 (R 3 (R 3 (R 3 (R 3 (R 9 (R 10 (R 4 h294 h53) h81) h87) (R 10 (R 4 (R 5 h259 h165) h120) h91))
    (R 10 (R 5 (R 4 h259 h223) h165) h81)) (R 11 h295 h19)) (R 9 (R 10 (R 4 h289 h120) h25) h20)) h42))
    h50) h293) h51))
    (R 7 (R 7 (R 11 (R 4 (R 5 h259 h115) h256) h60) h112) h76)) (R 7 (R 9 (R 4 (R 5 h259 h37) h244) h54)
    h3)) h39) h70)) h198) h160) h296) h116) h71) h38) h142) h22) h102) h44) h45) h4) h55) h155) h105)) (R
    6 (R 10 (R 2 (R 2 h63 h22) h102) h4) h31)) h173) h11) h169) h12) h170) h141)) h233) h234) h235) h236)
    h237) h238) h174) h85) h106) h175) h176) h220) h177) h178))
    (R 6 (R 8 (R 9 (R 10 (R 10 (R 11 (R 2 (R 1 (R 5 (R 6 (R 2 (R 1 (R 8 (R 5 (R 8 (R 6 (R 8 (R 6 (R 1 (R
    1 (R 11 (R 2 (R 2 (R 3 (R 3 (R 4 (R 4 (R 5 (R 5 (R 7 (R 7 (R 7 (R 7 (R 7 (R 10 (R 10 (R 3 (R 4 (R 5
    (R 1 (R 6 (R 9 (R 11 (R 2 (R 3 (R 9 (R 11 h297 h67) h87) h73) h153) h44) h56) h10)
    (R 6 (R 9 (R 11 (R 2 (R 4 (R 9 (R 11 h298 h88) h53) h27) h102) h23) h55) h31)) h165) h132) h25) h250)
    h247) h58) h38) h112) h76) h155) h173) h217) h134) h71) h84) h142) h136) h9) h45) h246) h221) h189)
    h268) h190) h269) h95) h96) h98) h99) h233) h234) h237) h238) h106) h175) h176) h220) h109) h178))
    (R 6 (R 8 (R 9 (R 10 (R 11 (R 1 (R 2 (R 2 (R 1 (R 7 (R 5 (R 6 (R 8 (R 8 (R 3 (R 4 (R 8 (R 8 (R 8 (R 1
    (R 2 (R 9 (R 1 (R 11 (R 2 (R 6 h9 h299) h60) h45) h56) h101) h213) h141)
    (R 1 (R 2 (R 3 (R 4 (R 5 (R 7 (R 3 (R 3 (R 3 (R 6 (R 7 (R 5 h7 h26) h13) h93)
    (R 9 (R 11 (R 11 (R 4 (R 4 h199 h53) h80) h67) h78) h87))
    (R 6 (R 10 (R 11 (R 10 (R 6 (R 1 h300 h31) h224) h229) h19) h91) h73))
    (R 10 (R 10 (R 11 (R 11 (R 4 (R 4 (R 5 (R 11 (R 1 (R 1 (R 9 (R 2 h205 h101) h56) h62) h295) h125)
    h184) h204) h88) h67) h78) h122) h81)) h28) h11) h133) h43) h170) h141))
    (R 1 (R 9 (R 2 (R 2 (R 2 (R 11 (R 6 (R 1 h45 h221) h301) h60) h101) h54) h136) h56) h183))
    (R 1 (R 1 (R 2 (R 2 (R 4 (R 5 (R 6 (R 4 (R 4 (R 4 (R 6 (R 10 (R 11 (R 10 (R 6 (R 2 (R 2 h188 h102)
    h9) h302) h229) h204) h120) h92) (R 6 (R 7 (R 5 h33 h8) h50) h71)) (R 9 (R 11 (R 3 h78 h87) h88)
    h53)) (R 6 (R 10 (R 1 (R 2 h116 h9) h24) h166) h92)) h27) h49) h83) h174) h136) h85) h68)) h134) h84)
    h268) h269) h233) h234) h236) h237) h238) h157) h23) h218) h219) h220) h109) h178))
    (R 6 (R 8 (R 9 (R 10 (R 11 (R 2 (R 1 (R 5 (R 6 (R 2 (R 1 (R 8 (R 5 (R 11 (R 8 (R 6 (R 8 (R 6 (R 1 (R
    1 (R 2 (R 2 (R 3 (R 3 (R 4 (R 4 (R 5 (R 5 (R 7 (R 7 (R 7 (R 7 (R 7 (R 10 (R 10 (R 3 (R 4 (R 5 (R 1 (R
    6 (R 8 (R 9 (R 11 (R 2 (R 4 (R 9 (R 11 h297 h17) h15) h83) h153) h44) h56) h141) h10)
    (R 6 (R 8 (R 9 (R 11 (R 2 (R 3 (R 9 (R 11 h298 h19) h20) h43) h102) h23) h55) h68) h31)) h165) h166)
    h163) h250) h247) h58) h38) h112) h76) h155) h173) h217) h134) h71) h84) h142) h136) h9) h246) h221)
    h189) h268) h190) h269) h94) h95) h96) h98) h99) h233) h234) h237) h238) h106) h219) h220) h109)
    h178)) h303) h304) h305) h306) h307) h308)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private lemma impossible (X : Axis H) (Y : Axis Hᵀ)
    (h : diff X Y 0 1 0 ≤ diff X Y 0 1 1) (k : diff X Y 0 1 1 ≤ diff X Y 0 1 2) : False := by
  obtain ⟨f,hf,u,v'⟩ := labels_exist X Y
  have e : (certificate hf u v' h k).val = 0 := by
    simp only [certificate,merge,cmpFact,jointFact,crossFact,rankFact,plusFact,minusFact,twiceFact,orderFact]
    decide +kernel
  have h₁ := (certificate hf u v' h k).property
  rw [e] at h₁
  exact Holds.empty h₁

private lemma no_four_four (h : CHad H) (hr : ∀ a, (layer H a).card ≤ 2)
    (hc : ∀ a, (layer Hᵀ a).card ≤ 2) (hr4 : countLayers H = 4)
    (hc4 : countLayers Hᵀ = 4) : False := by
  obtain ⟨X,-,-⟩ := axis_exists h hr hr4 (fun _ => 0)
  obtain ⟨Y,h₁,h₂⟩ := axis_exists h.transpose hc hc4 (gap H (X.f 0) (X.f 1))
  exact impossible X Y h₁ h₂

end Quad



namespace Quint
/-! Indices for five classes, analogously. 0,1 are double classes and 2,3,4 are singleton
classes. -/
private def num (i j : Fin 5) : ℕ :=
  ![0,3,5,6,6] (min i j) + (max i j).val - 1

private def cmpBits (i j : Fin 5) (s : Fin 3) : ℕ :=
  match num i j with
  | 0 => ![0xab2cb2e1670ccb32cce19998c66264b33313264c92,
      0x20010000000020001080488000024401104,
      0x54d34d1c98e334cd331c66663199134cccc899a269] s
  | 1 => ![0xef3cf3e2673c0f03cce78199066400f03320060480,
      0x50840c00001081822c88824000441208922,
      0x10c30c18908330fc321066443113db0fc89ed9725d] s
  | 2 => ![0xff2cf3e7e71cc003cce79999c80000f33321200000,
      0x40800200b0010082202166424044042480482,
      0xd3081018c334fc23104464219bdb088c9c97fb7d] s
  | 3 => ![0xff3cf3e7e73ccf32cce39999ce6424000000000000,
      0x4100080041104400040002100849b03321200482,
      0x820c1018822089331866642193924fccdedffb7d] s
  | 4 => ![0xdcf3cf1e19f30cc3333e6067019c00cc0ce0018060,
      0x20a2003000044006883a20030011001a0381,
      0x230c30c1440cc33cc8819910c443fc33e21fe47c1e] s
  | 5 => ![0xfcd3cf3f98f33003333e6667380000cccce0180000,
      0x1040010004c040408808419c03110100e00061,
      0x32c2080660ccb3c8c8111908663fc22321f07ff9e] s
  | 6 => ![0xfcf3cf3f99f33ccd331e6667399c03000000000000,
      0x1040040020441100020000840201c4c0ce0180061,
      0x208308064088222ccc199908643e0b3f31fe7ff9e] s
  | 7 => ![0xf3c03cff8000f000f001fe00f800003fc01ff80000,
      0xc300000f003f00fe001f0003ffc003e000001f,
      0xc3f00007ff00fc00f0001e007fc00003c0007ffe0] s
  | 8 => ![0xf3cf3cff800ff3fc00001e00f803ff000000000000,
      0xc30030007f00c000001e01f007c0003c01ff8001f,
      0xc00078000003fffe01e0078000fc3fe007ffe0] s
  | _ => ![0xfff00007ffffffc0000000007ffff000000000000,
      0xf00003ff80000000000001fff8000000000007ffff,
      0xfc0000000003fffffe00000000fffffff80000] s

private def badOne (i : Fin 5) : ℕ := if i = 0 then 0x5451450f8871df75110e3a23deeeedf777776eddb6
  else 0xa9249263a3147dde44628e897bbd9fddddecfbb3ed

private def badTwo : ℕ := 0xfffffffef7ff3ffffeffe7df3f7ffffffbffff7fdf

private def sortedBits : ℕ := 0x30000c0000cc00000000018c00024000000000002

private def lookup (x : Fin 5 → Fin 5) : ℕ :=
  (0x4b4b4b4b494891919149904891914990904891499090904800468e8e8e44438d8d8d8b8a89a7a78b8aa689a78b8aa6a6890000468e8e000088a5a54487438d8d8ba48a89a78ba48aa689000000468e00000088a500000088a5448787438d8ba4a48a8900000000460000000088000000008800000000884487878743003d8181813b3a8080807e7d7ca3a37e7da27ca37e7da2a27c33327a7a7a3000000000780000000078000000007800000000000076a0a0000000000074000000009e000000009e0000000000000076a00000000000000000000074000000009e000000000000000076000000000000000000000000000000740000000000003d81810000739d9d3b723a80807e9c7d7ca37e9c7da27c0000709a9a00000000006e0000000098000000009800000000336c327a7a6a0000000030000000007800000000780000000000000076a00000000000000000000074000000009e00000000000000007600000000000000000000000000000074000000000000003d81000000739d000000739d3b72723a807e9c9c7d7c000000709a000000000000000000006e000000009800000000000000709a000000000000000000006e000000009800000000336c6c327a6a000000006a000000003000000000780000000000000000760000000000000000000000000000007400000000000000003d0000000073000000007300000000733b7272723a00000000700000000000000000000000000000006e0000000000000000700000000000000000000000000000006e0000000000000000700000000000000000000000000000006e00000000336c6c6c326a000000006a000000006a00000000300000000000205e5e5e1e1d5d5d5d5b5a5997975b5a9659975b5a9696591615575757130000000055000000005500000000550000000000005394940000000000510000000092000000009200000000000000539400000000000000000000510000000092000000000000000053000000000000000000000000000000510000000008074f4f4f05000000004d000000004d000000004d0000000002014c4c4c00004b4b4b4a494891914a499048914a499090480000478f8f0000468e8e4544438d8d8c8b8a89a78c8b8aa689000000478f000000468e00000088a5454487438d8c8ba48a8900000000470000000046000000008800000000884544878743000041858500000000003f000000008300000000830000000000003e828200003d81813c3b3a80807f7e7d7ca37f7e7da27c3736357b7b3433327a7a31300000007978000000797800000000000077a100000076a0000000000075740000009f9e000000000000007700000000760000000000000000000075740000000000004185000000000000000000003f0000000083000000000000003e820000003d81000000739d3c3b723a807f7e9c7d7c000000719b000000709a00000000006f6e000000999800000037366d357b34336c327a6b6a000000313000000079780000000000000077000000007600000000000000000000757400000000000000410000000000000000000000000000003f00000000000000003e000000003d000000007300000000733c3b72723a00000000710000000070000000000000000000006f6e00000000000000710000000070000000000000000000006f6e00000037366d6d3534336c6c326b6a0000006b6a00000031300000000000205e5e00002f69691e2e1d5d5d5b685a59975b685a965900002c666600000000002a0000000064000000006400000000162815575726000000001300000000550000000055000000000000005394000000000000000000005100000000920000000000000000530000000000000000000000000000005100000000000024626200000000002200000000600000000060000000000000215f5f0000205e5e1f1e1d5d5d5c5b5a59975c5b5a96591a19185858171615575714130000005655000000565500000000000054950000005394000000000052510000009392000000000000005400000000530000000000000000000052510000000811074f4f0f0000000005000000004d000000004d000000000c0b0a50500908074f4f06050000004e4d0000004e4d0000000204014c4c0302014c4c0000004b4b4a4a4948914a4a499048000000478f000000478f000000468e454544438d8c8c8b8a89000000004700000000470000000046000000008845454487430000004185000000000000000000003f000000008300000000000000428600000041850000000000403f00000084830000000000003e820000003e820000003d813c3c3b3a807f7f7e7d7c373936357b383736357b343433327a313130000079797800000000000077000000007700000000760000000000757574000000000000410000000000000000000000000000003f000000000000000042000000004100000000000000000000403f000000000000003e000000003e000000003d00000000733c3c3b723a00000000710000000071000000007000000000006f6f6e00003739366d353837366d353434336c326b6b6a00003131300000000000205e0000002f690000002f691e2e2e1d5d5b68685a590000002c66000000000000000000002a0000000064000000000000002c66000000000000000000002a000000006400000000162828155726000000002600000000130000000055000000000000000053000000000000000000000000000000510000000000000024620000000000000000000022000000006000000000000000215f000000205e0000002f691f1e2e1d5d5c5b685a590000002d670000002c6600000000002b2a00000065640000001a192918581716281557272600000014130000005655000000000000005400000000530000000000000000000052510000000000002462000000000000000000002200000000600000000000000025630000002462000000000023220000006160000000000000215f000000215f000000205e1f1f1e1d5d5c5c5b5a591a1c1918581b1a19185817171615571414130000565655000000000000540000000054000000005300000000005252510000081111074f0f000000000f0000000005000000004d000000000c0b120a50090811074f100f00000006050000004e4d0000000c0e0b0a500d0c0b0a50090908074f06060500004e4e4d0000020404014c030204014c030302014c000000004b4a4a4a49480000000047000000004700000000470000000046454545444300000000410000000000000000000000000000003f000000000000000042000000004100000000000000000000403f000000000000004200000000420000000041000000000040403f0000000000003e000000003e000000003e000000003d3c3c3c3b3a373939363538373936353838373635343434333231313130000000000020000000002f000000002f000000002f1e2e2e2e1d000000002c0000000000000000000000000000002a00000000000000002c0000000000000000000000000000002a00000000000000002c0000000000000000000000000000002a00000000162828281526000000002600000000260000000013000000000000000024000000000000000000000000000000220000000000000000210000000020000000002f000000002f1f1e2e2e1d000000002d000000002c000000000000000000002b2a000000000000002d000000002c000000000000000000002b2a0000001a1929291817162828152726000000272600000014130000000000000024000000000000000000000000000000220000000000000000250000000024000000000000000000002322000000000000002100000000210000000020000000002f1f1f1e2e1d000000002d000000002d000000002c00000000002b2b2a00001a1c1929181b1a19291817171628152727260000141413000000000000240000000000000000000000000000002200000000000000002500000000240000000000000000000023220000000000000025000000002500000000240000000000232322000000000000210000000021000000002100000000201f1f1f1e1d1a1c1c19181b1a1c19181b1b1a19181717171615141414130008111111070f000000000f000000000f0000000005000000000c0b12120a0908111107100f000000100f00000006050000000c0e0b120a0d0c0b120a090908110710100f000006060500000c0e0e0b0a0d0c0e0b0a0d0d0c0b0a0909090807060606050002040404010302040401030302040103030302010000000000
    >>> (8 * ((x 0).val + 5 * (x 1).val + 25 * (x 2).val + 125 * (x 3).val +
      625 * (x 4).val))) % 256

variable {α : Type} [LinearOrder α]

private def side (x : Fin 5 → α) (P : Fin 5 → Prop) :=
  (∀ i, P i ↔ ∀ j, x i ≤ x j) ∨ (∀ i, P i ↔ ∀ j, x j ≤ x i)

private def live (x : Fin 5 → α) := (¬ ∀ i, x i = x 3) ∧ ∀ i : Fin 5, 2 ≤ i → ¬side x (· = i)

private def comparison (x y : α) : Fin 3 := if x < y then 0 else if x = y then 1 else 2

private def fits (x : Fin 5 → α) (d : ℕ) :=
  d < 168 ∧
  (∀ i j, i < j → ∀ s, (cmpBits i j s).testBit d = true ↔ comparison (x i) (x j) = s) ∧
  (∀ i, i < 2 → (badOne i).testBit d = false → side x (· = i)) ∧
  (badTwo.testBit d = false → side x (fun t => t = 0 ∨ t = 2)) ∧
  (x 0 ≤ x 2 → x 2 ≤ x 3 → x 3 ≤ x 4 → x 4 ≤ x 1 → sortedBits.testBit d = true)

private instance decSide (x : Fin 5 → Fin 5) (P : Fin 5 → Prop) [DecidablePred P] :
    Decidable (side x P) := by unfold side; infer_instance
private instance decLive (x : Fin 5 → Fin 5) : Decidable (live x) := by unfold live; infer_instance
set_option synthInstance.maxSize 4096 in
private instance decFits (x : Fin 5 → Fin 5) (d : ℕ) : Decidable (fits x d) := by
  unfold fits side
  infer_instance

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 4096 in
private lemma valid_table : ∀ a b c d e : Fin 5, live ![a,b,c,d,e] →
    fits ![a,b,c,d,e] (lookup ![a,b,c,d,e]) := by decide +kernel

private lemma exists_fits (x : Fin 5 → ℝ) (hx : live x) : ∃ d, fits x d := by
  let S := univ.image x
  have hc : S.card ≤ 5 := card_image_le.trans (by simp)
  let f : S ↪o Fin 5 := (S.orderIsoOfFin rfl).symm.toOrderEmbedding.trans
    (Fin.castLEOrderEmb hc)
  let y (i : Fin 5) := f ⟨x i,mem_image_of_mem x (mem_univ _)⟩
  have hle (i j) : y i ≤ y j ↔ x i ≤ x j := f.le_iff_le
  have hlt (i j) : y i < y j ↔ x i < x j := f.lt_iff_lt
  have he (i j) : y i = y j ↔ x i = x j := f.injective.eq_iff.trans Subtype.ext_iff
  have htab : live y → fits y (lookup y) := by
    have hy : ![y 0,y 1,y 2,y 3,y 4] = y := by funext i; fin_cases i <;> rfl
    simpa only [hy] using valid_table (y 0) (y 1) (y 2) (y 3) (y 4)
  specialize htab (by simpa only [live,side,he,hle] using hx)
  exact ⟨lookup y,by simpa only [fits,side,comparison,he,hlt,hle] using htab⟩

/-- A clause holds if, in some direction, the actual index lies in the 168-bit set of that
direction. -/
private def Holds (f : ℕ → ℕ) (z : ℕ) := ∃ i, z.testBit (168*i + f i) = true

private def liftBits (i m : ℕ) := m <<< (168*i)

private def fullBits : ℕ := 2^168 - 1

private def resolve (i a b : ℕ) :=
  (a &&& b) ||| ((a ||| b) ^^^ ((a ||| b) &&& liftBits i fullBits))

variable {f : ℕ → ℕ} {z₁ z₂ : ℕ}

private lemma Holds.lift {i m : ℕ} (h : m.testBit (f i) = true) :
    Holds f (liftBits i m) := by
  exact ⟨i,by simp [liftBits,Nat.testBit_shiftLeft,h]⟩

private lemma Holds.either (h : Holds f z₁ ∨ Holds f z₂) : Holds f (z₁ ||| z₂) := by
  rcases h with ⟨i,hi⟩|⟨i,hi⟩ <;> exact ⟨i,by simp [hi,Nat.testBit_or]⟩

private lemma Holds.step (hf : ∀ i, f i < 168) (d : ℕ) (ha : Holds f z₁) (hb : Holds f z₂) :
    Holds f (resolve d z₁ z₂) := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  have hn (l) (hl : l ≠ d) : (liftBits d fullBits).testBit (168*l + f l) = false := by
    simp only [liftBits,fullBits,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,
      Bool.and_eq_false_imp,decide_eq_true_eq,decide_eq_false_iff_not]
    have := hf l
    omega
  by_cases h1 : i = d
  · by_cases h2 : j = d
    · subst i j
      exact ⟨d,by simp [resolve,Nat.testBit_or,Nat.testBit_and,hi,hj]⟩
    exact ⟨j,by simp [resolve,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,hn j h2,hj]⟩
  exact ⟨i,by simp [resolve,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,hn i h1,hi]⟩

private lemma Holds.empty (h : Holds f 0) : False := by
  obtain ⟨i,hi⟩ := h
  simp at hi


private structure Axis (H : Matrix (ZMod 7) (ZMod 7) ℂ) where
  mat : CHad H
  f : Fin 5 → ZMod 7
  g : Fin 5 → ZMod 7
  pair : TwoPairs H (f 0) (g 0) (f 1) (g 1)
  single : ∀ i, 2 ≤ i → g i = f i
  mem : ∀ i, 2 ≤ i → f i ∈ rest7 (f 0) (g 0) (f 1) (g 1)
  dif : Function.Injective (fun i => wt H (f i))
  cover : ∀ t, ∃ i, t = f i ∨ t = g i

variable (X : Axis H) (Y : Axis Hᵀ)

private lemma Axis.row (i) : wt H (X.g i) = wt H (X.f i) := by
  by_cases h : 2 ≤ i
  · rw [X.single i h]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · exact X.pair.row
  exact X.pair.flip.row

private lemma Axis.neq (i : Fin 5) (hi : i < 2) : X.f i ≠ X.g i := by
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · exact X.pair.aa
  exact X.pair.bb

private lemma Axis.inj : Function.Injective X.f :=
  fun _ _ h => X.dif (congrArg (wt H) h)

set_option maxHeartbeats 800000 in
private lemma axis_exists (o : Pairs5 H a A b B) (F : ZMod 7 → ℝ) :
    ∃ X : Axis H, X.f 0 = a ∧ X.f 1 = b ∧
      F (X.f 2) ≤ F (X.f 3) ∧ F (X.f 3) ≤ F (X.f 4) := by
  obtain ⟨p,q,r,hpq,hpr,hqr,e,h₁,h₂⟩ := sorted_three o.rest F
  have mp : p ∈ rest7 a A b B := by rw [e]; simp
  have mq : q ∈ rest7 a A b B := by rw [e]; simp
  have mr : r ∈ rest7 a A b B := by rw [e]; simp
  have hn (i) (hi : i ∈ rest7 a A b B) : wt H i ≠ wt H a ∧ wt H i ≠ wt H b := by
    simp only [Ne,← mem_layer,o.one,o.two,mem_insert,mem_singleton]
    simp only [rest7,mem_compl,mem_insert,mem_singleton] at hi
    clear * - hi; tauto
  have h₃ : wt H p ≠ wt H q := fun h => hpq (o.single p mp q h)
  have h₄ : wt H p ≠ wt H r := fun h => hpr (o.single p mp r h)
  have h₅ : wt H q ≠ wt H r := fun h => hqr (o.single q mq r h)
  obtain ⟨p1,p2⟩ := hn p mp
  obtain ⟨q1,q2⟩ := hn q mq
  obtain ⟨r1,r2⟩ := hn r mr
  refine ⟨⟨o.mat,![a,b,p,q,r],![A,B,p,q,r],o.toTwoPairs,?_,?_,?_,?_⟩,rfl,rfl,h₁,h₂⟩
  · intro i hi
    fin_cases i <;> first | rfl | exact (absurd hi (by decide))
  · intro i hi
    fin_cases i <;> first | exact (absurd hi (by decide)) | exact mp | exact mq | exact mr
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [o.diff,o.diff.symm,h₃,h₃.symm,h₄,h₄.symm,h₅,h₅.symm,p1,p2,q1,q2,r1,r2,
        p1.symm,p2.symm,q1.symm,q2.symm,r1.symm,r2.symm] at hij ⊢
  intro t
  have he : t ∈ rest7 a A b B ↔ t ∈ ({p,q,r} : Finset _) := by rw [e]
  simp only [rest7,mem_compl,mem_insert,mem_singleton] at he
  have hcov : t = a ∨ t = A ∨ t = b ∨ t = B ∨ t = p ∨ t = q ∨ t = r := by clear * - he; tauto
  rcases hcov with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨0,.inl rfl⟩
  · exact ⟨0,.inr rfl⟩
  · exact ⟨1,.inl rfl⟩
  · exact ⟨1,.inr rfl⟩
  · exact ⟨2,.inl rfl⟩
  · exact ⟨3,.inl rfl⟩
  · exact ⟨4,.inl rfl⟩

variable {l m n i₁ i₂ i₃ : Fin 5}

private def EndSet (x : Fin 5 → ℝ) (P : Fin 5 → Prop) := side x P
private def Edge (x : Fin 5 → ℝ) (i : Fin 5) := EndSet x (fun t => t = i)


private noncomputable def diff (l m d : Fin 5) :=
  gap H (X.f l) (X.f m) (Y.f d)

open Quad
private lemma low_cover (l m : Fin 5) (P : Fin 5 → Prop)
    (e : ∀ i, P i ↔ ∀ j, diff X Y l m i ≤ diff X Y l m j) (x y t : ZMod 7)
    (hx : wt H x = wt H (X.f l)) (hy : wt H y = wt H (X.f m)) :
    t ∈ floorSet H x y ↔ ∃ i, P i ∧ (t = Y.f i ∨ t = Y.g i) := by
  have hg (i u) (hi : u = Y.f i ∨ u = Y.g i) : gap H x y u = diff X Y l m i := by
    have hh : wt Hᵀ u = wt Hᵀ (Y.f i) := by rcases hi with rfl|rfl; exact rfl; exact Y.row _
    unfold diff gap
    rw [hx,hy]
    simp only [← wt_transpose (H:=H),hh]
  rw [floor_mem]
  constructor
  · intro h
    obtain ⟨i,hi⟩ := Y.cover t
    refine ⟨i,(e _).mpr ?_,hi⟩
    intro j
    rw [← hg _ t hi,← hg j _ (.inl rfl)]
    exact h _
  rintro ⟨i,hp,hi⟩ u
  obtain ⟨j,hj⟩ := Y.cover u
  rw [hg _ _ hi,hg _ _ hj]
  exact (e _).mp hp j

private lemma end_cover {P : Fin 5 → Prop} (e : EndSet (diff X Y l m) P) (x y : ZMod 7)
    (hx : wt H x = wt H (X.f l)) (hy : wt H y = wt H (X.f m))
    (S : Finset (ZMod 7)) (hs : ∀ t, t ∈ S ↔ ∃ i, P i ∧ (t = Y.f i ∨ t = Y.g i)) :
    floorSet H x y = S ∨ floorSet H y x = S := by
  rcases e with he|he
  · exact .inl (Finset.ext fun t => (low_cover X Y _ _ P he x y t hx hy).trans (hs t).symm)
  have he' (i) : P i ↔ ∀ j, diff X Y m l i ≤ diff X Y m l j := by
    rw [he]
    apply forall_congr'
    intro j
    unfold diff gap
    constructor <;> intro hh <;> linarith
  exact .inr (Finset.ext fun t => (low_cover X Y _ _ P he' y x t hy hx).trans (hs t).symm)

private noncomputable def V (r l i : Fin 5) := rat Hᵀ (Y.f l) (Y.g l) (X.f r) (X.f i)
private noncomputable def w (r l i : Fin 5) := rat Hᵀ (Y.f l) (Y.g l) (X.f r) (X.g i)

private lemma base (r l : Fin 5) : V X Y r l r = 1 := div_self (cnz7 Y.mat _ _ _)

private lemma v_nz (r l i : Fin 5) : V X Y r l i ≠ 0 := rat_ne Y.mat _ _ _ _

private def Link (i l m : Fin 5) := ∀ r, V X Y r i l = w X Y r i l ∧
    V X Y r i m = w X Y r i m ∧ V X Y r i l = -V X Y r i m

private lemma link_of_edge (hd : l ≠ m) (hi : i₁ < 2)
    (e : Edge (diff X Y l m) i₁) : Link X Y i₁ l m := by
  intro r
  have aux (x y) (hx : wt H x = wt H (X.f l)) (hy : wt H y = wt H (X.f m)) :
      rat Hᵀ (Y.f i₁) (Y.g i₁) (X.f r) x = -rat Hᵀ (Y.f i₁) (Y.g i₁) (X.f r) y := by
    have ne : x ≠ y := fun e => hd (X.dif (hx.symm.trans (e ▸ hy)))
    have hh (u z) (hu : u ≠ z) (hs : floorSet H u z = {Y.f i₁,Y.g i₁}) :
        rat Hᵀ (Y.f i₁) (Y.g i₁) (X.f r) u = -rat Hᵀ (Y.f i₁) (Y.g i₁) (X.f r) z := by
      have hl := low_sum7 X.mat u z hu
      rw [hs,sum_pair (Y.neq _ hi)] at hl
      have h₁ := cross_codes X.mat z u (Y.f i₁) (Y.g i₁)
      rw [show code7 H z u (Y.g i₁) = - code7 H z u (Y.f i₁) by linear_combination hl,
        neg_div,div_self (cnz7 X.mat _ _ _),div_eq_iff (cnz7 Y.mat _ _ _),neg_mul,one_mul] at h₁
      unfold rat
      rw [h₁,neg_div]
    rcases end_cover X Y e x y hx hy {Y.f i₁,Y.g i₁} (by simp) with h1|h2
    · exact hh x y ne h1
    exact (opp_symm).mpr (hh y x ne.symm h2)
  have h₁ := aux _ _ rfl rfl
  have h₂ := aux _ _ (X.row l) rfl
  have h₃ := aux _ _ rfl (X.row m)
  exact ⟨h₁.trans h₂.symm,neg_injective (h₁.symm.trans h₃),h₁⟩






private lemma Axis.sum (hl : l < 2) (hm : m < 2) (hd : l ≠ m)
    (F : ZMod 7 → k7) (hs : ∑ x, F x = 0) :
    F (X.f l) + F (X.g l) + F (X.f m) + F (X.g m) +
    F (X.f 2) + F (X.f 3) + F (X.f 4) = 0 := by
  have hr : rest7 (X.f 0) (X.g 0) (X.f 1) (X.g 1) = {X.f 2,X.f 3,X.f 4} := by
    symm
    apply eq_of_subset_of_card_le
    · simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨X.mem _ (by decide),X.mem _ (by decide),X.mem _ (by decide)⟩
    rw [X.pair.rest,card_eq_three.mpr ⟨_,_,_,X.inj.ne (by decide : (2 : Fin 5) ≠ 3),
      X.inj.ne (by decide : (2 : Fin 5) ≠ 4),X.inj.ne (by decide : (3 : Fin 5) ≠ 4),rfl⟩]
  have e := (sum_compl_add_sum (rest7 (X.f 0) (X.g 0) (X.f 1) (X.g 1)) F).trans hs
  conv_lhs at e => rhs; rw [hr]
  obtain ⟨a1,a2,a3,a4⟩ := X.pair.dist
  rw [rest7,compl_compl,sum_insert (by simp [X.pair.aa,a1,a2]),
    sum_insert (by simp [a3,a4]),sum_pair X.pair.bb,
    sum_insert (by simp [X.inj.eq_iff]),sum_pair (X.inj.ne (by decide : (3 : Fin 5) ≠ 4))] at e
  rcases (show l = 0 ∧ m = 1 ∨ l = 1 ∧ m = 0 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    linear_combination e

private lemma rat_sum (hi : i₁ < 2) (r : Fin 5) :
    let F := rat Hᵀ (Y.f i₁) (Y.g i₁) (X.f r)
    ∑ x, F x = 0 ∧ ∑ x, (F x)⁻¹ = 0 := by
  obtain ⟨hs,ht⟩ := codes_sum Y.mat (Y.neq _ hi) (Y.row i₁).symm
  intro F
  constructor
  · simp only [F,rat,← sum_div,hs,zero_div]
  simp only [F,rat,inv_div]
  simp only [div_eq_mul_inv,← mul_sum,ht,mul_zero]

private lemma squares (hi : i₁ < 2) (e : Link X Y i₁ 0 1)
    (hl : 2 ≤ l) (hm : 2 ≤ m) (hd : l ≠ m) :
    V X Y 0 i₁ l ^ 2 ≠ V X Y 0 i₁ m ^ 2 := by
  obtain ⟨hs,ht⟩ := rat_sum X Y hi 0
  obtain ⟨a₁,a₂,a₃⟩ := e 0
  exact X.pair.rest_ne _ (rat_ne Y.mat _ _ _) hs ht a₁ a₂ (opp_symm.mp a₃)
    (X.mem l hl) (X.mem m hm) (X.inj.ne hd)

private lemma extra_bad {j : Fin 5} (hi : i₁ < 2) (e : Link X Y i₁ 0 1)
    (hj : j < 2) (hn : n < 2) (hl : 2 ≤ l) (hm : 2 ≤ m) (hd : j ≠ n ∨ l ≠ m)
    (a₁ : Link X Y i₁ j l) (a₂ : Link X Y i₁ n m) : False := by
  have he := (e 0).2.2
  have h₁ := (a₁ 0).2.2
  have h₂ := (a₂ 0).2.2
  have hc (r : Fin 5) (hr : r < 2) : V X Y 0 i₁ r ^ 2 = V X Y 0 i₁ 1 ^ 2 := by
    rcases (show r = 0 ∨ r = 1 by omega) with rfl|rfl
    · rw [he,neg_sq]
    · rfl
  have h : l = m := by
    by_contra h
    exact squares X Y hi e hl hm h (by rw [← neg_sq (V X Y 0 i₁ l),← h₁,hc j hj,
      ← hc n hn,h₂,neg_sq])
  subst m
  have hx : V X Y 0 i₁ 0 = V X Y 0 i₁ 1 := by
    rcases (show (j = 0 ∧ n = 1) ∨ (j = 1 ∧ n = 0) by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      first | exact h₁.trans h₂.symm | exact h₂.trans h₁.symm
  apply mul_ne_zero ne_two_k7 (v_nz X Y 0 i₁ 1)
  linear_combination he - hx

/-- The two values of the other double row class are determined by the sum of the seven terms and
the sum of their inverses. -/
private lemma roots (hi : i₁ < 2) (hl : l < 2) (hm : m < 2) (hd : l ≠ m)
    (e₂ : Link X Y i₁ m 3) (e₃ : Link X Y i₁ 2 4) :
    Split (V X Y m i₁ l) (w X Y m i₁ l) := by
  obtain ⟨hs,ht⟩ := rat_sum X Y hi m
  have he := X.sum hl hm hd _ hs
  have hf := X.sum hl hm hd _ ht
  have bx := base X Y m i₁
  have bw := (e₂ m).1.symm.trans bx
  have b3 := (e₂ m).2.2
  have b4 := (e₃ m).2.2
  let x := V X Y m i₁ l
  let y := w X Y m i₁ l
  change x + y + V X Y m i₁ m + w X Y m i₁ m +
    V X Y m i₁ 2 + V X Y m i₁ 3 + V X Y m i₁ 4 = 0 at he
  change x⁻¹ + y⁻¹ + (V X Y m i₁ m)⁻¹ + (w X Y m i₁ m)⁻¹ +
    (V X Y m i₁ 2)⁻¹ + (V X Y m i₁ 3)⁻¹ + (V X Y m i₁ 4)⁻¹ = 0 at hf
  have b3' : V X Y m i₁ 3 = -1 := by rw [opp_symm.mp b3,bx]
  rw [bx,bw,b4,b3'] at he hf
  rw [inv_neg,inv_neg,inv_one] at hf
  have hn : x ≠ 0 := v_nz X Y _ _ _
  have hy : y ≠ 0 := rat_ne Y.mat _ _ _ _
  have h₁ : x+y = -1 := by linear_combination he
  have h₂ : x⁻¹+y⁻¹ = -1 := by linear_combination hf
  field_simp at h₂
  exact ⟨h₁,by linear_combination h₂ - h₁⟩



private lemma pass_bad (hl : l < 2) (hm : m < 2) (hd : l ≠ m)
    (he : side (diff X Y l m) (fun t => t = 0 ∨ t = 2))
    (h₁ : Link X Y 0 m 3) (h₂ : Link X Y 0 2 4) (h₃ : Link Y X l 1 2)
    (h₄ : Link Y X l 1 3) (h₅ : Link Y X l 2 4) : False := by
  have e := end_cover X Y (l:=l) (m:=m) (P:=fun t => t = 0 ∨ t = 2)
    he _ _ rfl rfl {Y.f 0,Y.g 0,Y.f 2} (by
      intro t
      simp only [mem_insert,mem_singleton,or_and_right,exists_or,exists_eq_left,
        Y.single 2 (by decide),or_self]; tauto)
  have h := Y.mem 2 (by decide)
  simp only [rest7,mem_compl,mem_insert,mem_singleton,not_or] at h
  have hv := roots X Y (by decide : (0 : Fin 5) < 2) hl hm hd h₁ h₂
  have hu := roots Y X hl (by decide : (0 : Fin 5) < 2) (by decide : (1 : Fin 5) < 2)
    (by decide) h₄ h₅
  have hx : V Y X 1 l 2 = -1 := by rw [opp_symm.mp (h₃ 1).2.2,base Y X 1 l]
  have hw := transfer (S:={Y.f 2}) (s:=X.f m) (r:=Y.f 1) X.mat
    (fun e => hd (X.dif e)) (X.row l) Y.pair.aa (by simp [Ne.symm h.1])
    (by simp [Ne.symm h.2.1]) e (ε:=-1) (by norm_num) hu
    (by intro t ht; rw [mem_singleton] at ht; subst t; exact hx)
  change -1 * (V X Y m 0 l + w X Y m 0 l) = -V X Y m 0 m at hw
  rw [hv.1,base] at hw
  apply ne_two_k7
  linear_combination hw


private lemma live_diff (h : l ≠ m) : live (diff X Y l m) := by
  constructor
  · intro ht
    have hh (u) : gap H (X.f l) (X.f m) u = diff X Y l m 3 := by
      obtain ⟨i,hi⟩ := Y.cover u
      have hu : wt Hᵀ u = wt Hᵀ (Y.f i) := by rcases hi with rfl|rfl; exact rfl; exact Y.row _
      rw [← ht i]
      simp only [diff,gap,← wt_transpose (H:=H),hu]
    have hz := hh 0
    rw [gap,wt_zero X.mat,wt_zero X.mat,sub_self] at hz
    apply h (X.dif _)
    exact funext fun u => sub_eq_zero.mp ((hh u).trans hz.symm)
  intro j hj he
  have e := end_cover X Y (l:=l) (m:=m) (P:=(· = j)) he _ _ rfl rfl {Y.f j}
    (by simp [Y.single j hj])
  rcases e with e|e
  · have hh := floor_bound X.mat (X.f l) (X.f m)
    simp [e] at hh
  · have hh := floor_bound X.mat (X.f m) (X.f l)
    simp [e] at hh

private def Labels (f : ℕ → ℕ) (o : ℕ) :=
  ∀ l m, l < m → fits (diff X Y l m) (f (o + num l m))

private def first : ℕ → Fin 5
  | 0 | 1 | 2 | 3 => 0
  | 4 | 5 | 6 => 1
  | 7 | 8 => 2
  | _ => 3

private def second : ℕ → Fin 5
  | 0 => 1
  | 1 | 4 => 2
  | 2 | 5 | 7 => 3
  | _ => 4

set_option maxHeartbeats 800000 in
private lemma labels_exist : ∃ f : ℕ → ℕ,
    (∀ i, f i < 168) ∧ Labels X Y f 0 ∧ Labels Y X f 10 := by
  have ht (u v : Fin 5) : ∃ k, k < 168 ∧ (u < v → fits (diff X Y u v) k) := by
    by_cases h : u < v
    · obtain ⟨k,hk⟩ := exists_fits _ (live_diff X Y h.ne)
      exact ⟨k,hk.1,fun _ => hk⟩
    exact ⟨0,by decide,fun e => (h e).elim⟩
  have hu (u v : Fin 5) : ∃ k, k < 168 ∧ (u < v → fits (diff Y X u v) k) := by
    by_cases h : u < v
    · obtain ⟨k,hk⟩ := exists_fits _ (live_diff Y X h.ne)
      exact ⟨k,hk.1,fun _ => hk⟩
    exact ⟨0,by decide,fun e => (h e).elim⟩
  choose k hk hv using ht
  choose j hj hw using hu
  refine ⟨fun i => if i < 10 then k (first i) (second i) else j (first (i-10)) (second (i-10)),
    fun i => ?_,?_,?_⟩
  · dsimp only
    split
    · exact hk _ _
    exact hj _ _
  · intro a b h
    fin_cases a <;> fin_cases b <;> first | exact (absurd h (by decide)) | exact hv _ _ h
  intro a b h
  fin_cases a <;> fin_cases b <;> first | exact (absurd h (by decide)) | exact hw _ _ h



private lemma num_swap (i j) : num i j = num j i := by
  unfold num
  rw [min_comm,max_comm]

private lemma end_swap {P : Fin 5 → Prop} (e : EndSet (diff X Y l m) P) :
    EndSet (diff X Y m l) P := by
  have hh (i j) : diff X Y m l i ≤ diff X Y m l j ↔ diff X Y l m j ≤ diff X Y l m i := by
    unfold diff gap
    constructor <;> intro h <;> linarith
  simpa only [EndSet,side,hh,or_comm] using e

private def solo (o : ℕ) (i l m : Fin 5) := liftBits (o + num l m) (badOne i)
private def duo (o : ℕ) := liftBits (o + num 0 1) badTwo

variable {X : Axis H} {Y : Axis Hᵀ} {o o' : ℕ}

private lemma Labels.link (u : Labels X Y f o) (hi : i₁ < 2) (hl : l ≠ m)
    (h : ¬ Holds f (solo o i₁ l m)) : Link X Y i₁ l m := by
  apply link_of_edge X Y hl hi
  have hh : (badOne i₁).testBit (f (o + num l m)) = false :=
    Bool.eq_false_iff.mpr fun he => h (Holds.lift he)
  rcases lt_or_gt_of_ne hl with hlt|hgt
  · exact (u l m hlt).2.2.1 i₁ hi hh
  rw [num_swap] at hh
  exact end_swap X Y ((u m l hgt).2.2.1 i₁ hi hh)

private lemma Labels.dual (u : Labels X Y f o) (hl : l < 2) (hm : m < 2)
    (hd : l ≠ m) (h : ¬ Holds f (duo o)) :
    side (diff X Y l m) (fun t => t = 0 ∨ t = 2) := by
  have hh : badTwo.testBit (f (o + num 0 1)) = false :=
    Bool.eq_false_iff.mpr fun he => h (Holds.lift he)
  have he := (u 0 1 (by decide)).2.2.2.1 hh
  rcases (show l = 0 ∧ m = 1 ∨ l = 1 ∧ m = 0 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact he
  exact end_swap X Y he

private def Fact (f : ℕ → ℕ) := {z : ℕ // Holds f z}

private lemma denied (h : ¬ Holds f (z₁ ||| z₂)) : ¬ Holds f z₁ ∧ ¬ Holds f z₂ :=
  ⟨fun e => h (Holds.either (.inl e)),fun e => h (Holds.either (.inr e))⟩

private lemma cmp_eq (u : Labels X Y f o) (v' : Labels Y X f o') (hl : l < m) (hi : i₁ < i₂)
    (z : Fin 3) :
    (cmpBits i₁ i₂ z).testBit (f (o + num l m)) =
      (cmpBits l m z).testBit (f (o' + num i₁ i₂)) := by
  rw [Bool.eq_iff_iff,(u _ _ hl).2.1 _ _ hi z,(v' _ _ hi).2.1 _ _ hl z]
  have hlt : diff X Y l m i₁ < diff X Y l m i₂ ↔ diff Y X i₁ i₂ l < diff Y X i₁ i₂ m := by
    simp only [diff,gap,wt_transpose]
    constructor <;> intro h <;> linarith
  have he : diff X Y l m i₁ = diff X Y l m i₂ ↔ diff Y X i₁ i₂ l = diff Y X i₁ i₂ m := by
    simp only [diff,gap,wt_transpose]
    constructor <;> intro h <;> linarith
  simp only [comparison,hlt,he]

private def cmpFact (u : Labels X Y f o) (v' : Labels Y X f o') (l m i j : Fin 5) (z : Fin 3)
    (hl : l < m) (hi : i < j) : Fact f :=
  ⟨liftBits (o + num l m) (fullBits ^^^ cmpBits i j z) ||| liftBits (o' + num i j) (cmpBits l m z),
   Holds.either (by
    have h := cmp_eq u v' hl hi z
    by_cases hh : (cmpBits i j z).testBit (f (o + num l m)) = true
    · exact .inr (Holds.lift (h.symm.trans hh))
    exact .inl (Holds.lift (by
      rw [Nat.testBit_xor,fullBits,Nat.testBit_two_pow_sub_one,decide_eq_true (u _ _ hl).1,
        Bool.eq_false_iff.mpr hh]; rfl)) )⟩






private def crossFact (u : Labels X Y f o) (a i j : Fin 5) (ha : a < 2)
    (hi : 2 ≤ i) (hj : 2 ≤ j) (hd : i ≠ j) : Fact f :=
  ⟨solo o a 0 1 ||| solo o a i j,by
    by_contra h
    obtain ⟨e,e'⟩ := denied h
    have he := (u.link ha hd e' 0).2.2
    exact squares X Y ha (u.link ha (by decide) e) hi hj hd (by rw [he,neg_sq])⟩

private def extraFact (u : Labels X Y f o) (a i j b c : Fin 5) (ha : a < 2)
    (hi : i < 2) (hj : 2 ≤ j) (hb : b < 2) (hc : 2 ≤ c) (hne : i ≠ b ∨ j ≠ c) :
    Fact f :=
  ⟨solo o a 0 1 ||| (solo o a i j ||| solo o a b c),by
    by_contra h
    obtain ⟨e,h⟩ := denied h
    obtain ⟨e₁,e₂⟩ := denied h
    exact extra_bad X Y ha (u.link ha (by decide) e) hi hb hj hc hne
      (u.link ha (by omega) e₁) (u.link ha (by omega) e₂)⟩

private def passFact (u : Labels X Y f o) (v' : Labels Y X f o') (l m : Fin 5)
    (hl : l < 2) (hm : m < 2) (hd : l ≠ m) : Fact f :=
  ⟨duo o ||| (solo o 0 m 3 ||| (solo o 0 2 4 ||| (solo o' l 1 2 |||
      (solo o' l 1 3 ||| solo o' l 2 4)))),by
    by_contra h
    obtain ⟨e,h⟩ := denied h
    obtain ⟨a,h⟩ := denied h
    obtain ⟨b,h⟩ := denied h
    obtain ⟨c,h⟩ := denied h
    obtain ⟨d,k⟩ := denied h
    exact pass_bad X Y hl hm hd (u.dual hl hm hd e) (u.link (by decide) (by omega) a)
      (u.link (by decide) (by decide) b) (v'.link hl (by decide) c)
      (v'.link hl (by decide) d) (v'.link hl (by decide) k)⟩

private def Ordered5 (X : Axis H) (Y : Axis Hᵀ) :=
  let F := diff X Y 0 1
  F 0 ≤ F 2 ∧ F 2 ≤ F 3 ∧ F 3 ≤ F 4 ∧ F 4 ≤ F 1

private def orderFact (u : Labels X Y f o) (hs : Ordered5 X Y) : Fact f :=
  ⟨liftBits (o + num 0 1) sortedBits,
    Holds.lift ((u 0 1 (by decide)).2.2.2.2 hs.1 hs.2.1 hs.2.2.1 hs.2.2.2)⟩

private def merge (hf : ∀ i, f i < 168) (d : ℕ) (a b : Fact f) : Fact f :=
  ⟨resolve d a.val b.val,Holds.step hf d a.property b.property⟩


set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
private def certificate (hf : ∀ i, f i < 168) (u : Labels X Y f 0) (v' : Labels Y X f 10)
    (h : Ordered5 X Y) (k : Ordered5 Y X) : Fact f :=
  let R := merge hf
  let c0 := cmpFact v' u 1 2 3 4 1 (by decide) (by decide)
  let c1 := cmpFact u v' 3 4 0 4 0 (by decide) (by decide)
  let c2 := cmpFact u v' 3 4 0 3 2 (by decide) (by decide)
  let c3 := cmpFact u v' 2 4 1 2 1 (by decide) (by decide)
  let c4 := cmpFact v' u 0 4 2 4 1 (by decide) (by decide)
  let c5 := cmpFact u v' 2 4 0 4 0 (by decide) (by decide)
  let c6 := cmpFact u v' 2 4 0 3 0 (by decide) (by decide)
  let c7 := cmpFact v' u 0 4 2 3 1 (by decide) (by decide)
  let c8 := cmpFact v' u 0 4 2 3 0 (by decide) (by decide)
  let c9 := cmpFact v' u 0 3 2 3 1 (by decide) (by decide)
  let c10 := cmpFact v' u 0 3 2 3 0 (by decide) (by decide)
  let c11 := cmpFact v' u 2 4 0 2 2 (by decide) (by decide)
  let c12 := cmpFact u v' 0 2 2 3 2 (by decide) (by decide)
  let c13 := cmpFact u v' 3 4 2 4 0 (by decide) (by decide)
  let c14 := cmpFact u v' 3 4 2 3 1 (by decide) (by decide)
  let c15 := cmpFact u v' 3 4 0 4 2 (by decide) (by decide)
  let c16 := cmpFact u v' 3 4 0 3 0 (by decide) (by decide)
  let c17 := cmpFact v' u 0 4 2 4 2 (by decide) (by decide)
  let c18 := cmpFact v' u 0 1 2 4 0 (by decide) (by decide)
  let c19 := cmpFact u v' 2 3 2 4 1 (by decide) (by decide)
  let c20 := cmpFact u v' 2 3 2 3 0 (by decide) (by decide)
  let c21 := cmpFact u v' 2 3 0 3 0 (by decide) (by decide)
  let c22 := cmpFact u v' 2 3 0 1 0 (by decide) (by decide)
  let c23 := cmpFact u v' 0 2 2 3 1 (by decide) (by decide)
  let c24 := cmpFact u v' 0 2 0 4 2 (by decide) (by decide)
  let c25 := cmpFact u v' 3 4 0 4 1 (by decide) (by decide)
  let c26 := cmpFact v' u 0 3 2 4 2 (by decide) (by decide)
  let c27 := cmpFact u v' 2 3 2 3 1 (by decide) (by decide)
  let c28 := cmpFact u v' 2 3 0 4 0 (by decide) (by decide)
  let c29 := cmpFact u v' 0 2 3 4 1 (by decide) (by decide)
  let c30 := cmpFact u v' 0 2 2 3 0 (by decide) (by decide)
  let c31 := cmpFact v' u 2 3 3 4 1 (by decide) (by decide)
  let c32 := cmpFact u v' 2 3 3 4 1 (by decide) (by decide)
  let c33 := cmpFact u v' 0 3 3 4 1 (by decide) (by decide)
  let c34 := cmpFact u v' 0 3 2 4 0 (by decide) (by decide)
  let c35 := cmpFact u v' 0 3 2 3 0 (by decide) (by decide)
  let c36 := cmpFact v' u 3 4 3 4 0 (by decide) (by decide)
  let c37 := cmpFact v' u 2 4 3 4 1 (by decide) (by decide)
  let c38 := cmpFact v' u 3 4 2 3 0 (by decide) (by decide)
  let c39 := cmpFact u v' 2 3 2 4 0 (by decide) (by decide)
  let c40 := cmpFact v' u 3 4 0 3 0 (by decide) (by decide)
  let c41 := cmpFact u v' 3 4 3 4 1 (by decide) (by decide)
  let c42 := cmpFact u v' 2 3 3 4 0 (by decide) (by decide)
  let c43 := cmpFact v' u 1 2 3 4 0 (by decide) (by decide)
  let c44 := cmpFact v' u 0 2 3 4 1 (by decide) (by decide)
  let c45 := cmpFact v' u 0 2 2 4 1 (by decide) (by decide)
  let c46 := cmpFact v' u 1 2 2 3 0 (by decide) (by decide)
  let c47 := cmpFact v' u 0 2 2 3 1 (by decide) (by decide)
  let c48 := cmpFact u v' 0 3 0 2 0 (by decide) (by decide)
  let c49 := cmpFact u v' 0 2 0 2 1 (by decide) (by decide)
  let c50 := cmpFact u v' 0 2 0 2 0 (by decide) (by decide)
  let c51 := cmpFact u v' 0 3 2 4 1 (by decide) (by decide)
  let c52 := cmpFact u v' 0 3 2 3 1 (by decide) (by decide)
  let c53 := cmpFact u v' 0 4 3 4 1 (by decide) (by decide)
  let c54 := cmpFact u v' 0 4 2 4 1 (by decide) (by decide)
  let c55 := cmpFact u v' 0 4 2 3 1 (by decide) (by decide)
  let c56 := cmpFact u v' 2 4 3 4 1 (by decide) (by decide)
  let c57 := cmpFact u v' 2 4 2 4 0 (by decide) (by decide)
  let c58 := cmpFact u v' 2 4 2 3 0 (by decide) (by decide)
  let c59 := cmpFact v' u 2 4 2 3 1 (by decide) (by decide)
  let c60 := cmpFact v' u 2 4 2 3 0 (by decide) (by decide)
  let c61 := cmpFact v' u 2 3 2 3 1 (by decide) (by decide)
  let c62 := cmpFact v' u 2 3 2 3 0 (by decide) (by decide)
  let c63 := cmpFact u v' 3 4 2 3 0 (by decide) (by decide)
  let c64 := cmpFact v' u 2 4 0 3 0 (by decide) (by decide)
  let c65 := cmpFact u v' 3 4 2 4 1 (by decide) (by decide)
  let c66 := cmpFact u v' 3 4 0 2 0 (by decide) (by decide)
  let c67 := cmpFact u v' 2 4 0 2 0 (by decide) (by decide)
  let c68 := cmpFact u v' 2 3 0 2 1 (by decide) (by decide)
  let c69 := cmpFact u v' 2 3 0 2 0 (by decide) (by decide)
  let c70 := cmpFact u v' 0 4 0 2 1 (by decide) (by decide)
  let c71 := cmpFact u v' 0 4 0 2 0 (by decide) (by decide)
  let c72 := cmpFact u v' 0 3 0 2 1 (by decide) (by decide)
  let c73 := cmpFact v' u 0 4 2 4 0 (by decide) (by decide)
  let c74 := cmpFact v' u 0 3 2 4 1 (by decide) (by decide)
  let c75 := cmpFact v' u 0 3 2 4 0 (by decide) (by decide)
  let c76 := cmpFact v' u 3 4 0 2 0 (by decide) (by decide)
  let c77 := cmpFact v' u 3 4 3 4 1 (by decide) (by decide)
  let c78 := cmpFact v' u 3 4 2 4 1 (by decide) (by decide)
  let c79 := cmpFact v' u 3 4 2 4 0 (by decide) (by decide)
  let c80 := cmpFact u v' 0 2 2 4 1 (by decide) (by decide)
  let c81 := cmpFact u v' 3 4 3 4 0 (by decide) (by decide)
  let c82 := cmpFact u v' 2 4 2 3 1 (by decide) (by decide)
  let c83 := cmpFact v' u 0 3 3 4 1 (by decide) (by decide)
  let c84 := cmpFact v' u 0 3 3 4 0 (by decide) (by decide)
  let c85 := cmpFact u v' 3 4 0 1 0 (by decide) (by decide)
  let c86 := cmpFact u v' 3 4 0 2 1 (by decide) (by decide)
  let c87 := cmpFact v' u 0 2 2 3 0 (by decide) (by decide)
  let c88 := cmpFact v' u 0 4 3 4 1 (by decide) (by decide)
  let c89 := cmpFact u v' 2 4 0 4 2 (by decide) (by decide)
  let c90 := cmpFact u v' 2 4 0 3 2 (by decide) (by decide)
  let c91 := cmpFact u v' 2 4 0 2 1 (by decide) (by decide)
  let c92 := cmpFact u v' 0 2 2 4 0 (by decide) (by decide)
  let c93 := cmpFact v' u 2 4 2 4 1 (by decide) (by decide)
  let c94 := cmpFact v' u 2 3 2 4 1 (by decide) (by decide)
  let c95 := cmpFact v' u 2 4 0 2 0 (by decide) (by decide)
  let c96 := cmpFact v' u 0 2 3 4 0 (by decide) (by decide)
  let c97 := cmpFact v' u 0 2 2 4 0 (by decide) (by decide)
  let c98 := cmpFact u v' 1 3 3 4 1 (by decide) (by decide)
  let c99 := cmpFact v' u 2 3 1 3 0 (by decide) (by decide)
  let c100 := cmpFact u v' 2 4 2 3 2 (by decide) (by decide)
  let c101 := cmpFact u v' 0 2 2 4 2 (by decide) (by decide)
  let c102 := cmpFact u v' 0 2 0 4 0 (by decide) (by decide)
  let c103 := cmpFact v' u 0 4 3 4 2 (by decide) (by decide)
  let c104 := cmpFact v' u 1 2 2 3 1 (by decide) (by decide)
  let c105 := cmpFact v' u 0 2 1 3 1 (by decide) (by decide)
  let c106 := cmpFact v' u 0 2 0 2 0 (by decide) (by decide)
  let c107 := cmpFact u v' 1 2 3 4 1 (by decide) (by decide)
  let c108 := cmpFact v' u 0 3 1 2 0 (by decide) (by decide)
  let c109 := cmpFact v' u 0 3 0 4 2 (by decide) (by decide)
  let c110 := cmpFact v' u 0 4 3 4 0 (by decide) (by decide)
  let c111 := cmpFact u v' 0 2 0 3 0 (by decide) (by decide)
  let c112 := cmpFact u v' 0 2 0 3 1 (by decide) (by decide)
  let c113 := cmpFact v' u 3 4 1 4 0 (by decide) (by decide)
  let c114 := cmpFact v' u 2 4 1 4 0 (by decide) (by decide)
  let c115 := cmpFact v' u 3 4 1 3 2 (by decide) (by decide)
  let c116 := cmpFact v' u 2 4 1 3 2 (by decide) (by decide)
  let c117 := cmpFact u v' 1 3 2 3 1 (by decide) (by decide)
  let c118 := cmpFact v' u 0 3 0 3 2 (by decide) (by decide)
  let c119 := cmpFact v' u 0 2 1 4 0 (by decide) (by decide)
  let c120 := cmpFact v' u 0 2 1 3 0 (by decide) (by decide)
  let c121 := cmpFact u v' 1 2 0 2 0 (by decide) (by decide)
  let c122 := cmpFact v' u 0 2 0 4 0 (by decide) (by decide)
  let c123 := cmpFact v' u 0 2 0 3 0 (by decide) (by decide)
  let c124 := cmpFact v' u 0 2 0 2 1 (by decide) (by decide)
  let c125 := cmpFact u v' 0 2 0 4 1 (by decide) (by decide)
  let c126 := cmpFact u v' 2 3 0 4 1 (by decide) (by decide)
  let c127 := cmpFact u v' 0 2 3 4 0 (by decide) (by decide)
  let c128 := cmpFact u v' 0 4 0 4 1 (by decide) (by decide)
  let c129 := cmpFact u v' 0 4 0 4 0 (by decide) (by decide)
  let c130 := cmpFact v' u 3 4 2 3 1 (by decide) (by decide)
  let c131 := cmpFact v' u 2 4 1 3 0 (by decide) (by decide)
  let c132 := cmpFact v' u 2 4 1 2 2 (by decide) (by decide)
  let c133 := cmpFact u v' 1 2 2 3 1 (by decide) (by decide)
  let c134 := cmpFact v' u 2 4 3 4 0 (by decide) (by decide)
  let c135 := cmpFact v' u 3 4 1 3 0 (by decide) (by decide)
  let c136 := cmpFact u v' 1 3 2 4 1 (by decide) (by decide)
  let c137 := cmpFact v' u 3 4 1 2 2 (by decide) (by decide)
  let c138 := cmpFact v' u 3 4 1 2 0 (by decide) (by decide)
  let c139 := cmpFact u v' 1 2 2 4 1 (by decide) (by decide)
  let c140 := cmpFact u v' 1 3 2 4 2 (by decide) (by decide)
  let c141 := cmpFact v' u 0 2 1 2 0 (by decide) (by decide)
  let c142 := crossFact u 1 3 4 (by decide) (by decide) (by decide) (by decide)
  let c143 := crossFact u 1 2 4 (by decide) (by decide) (by decide) (by decide)
  let c144 := crossFact u 1 2 3 (by decide) (by decide) (by decide) (by decide)
  let c145 := cmpFact v' u 3 4 0 1 0 (by decide) (by decide)
  let c146 := cmpFact v' u 2 4 0 1 0 (by decide) (by decide)
  let c147 := cmpFact v' u 2 3 0 1 0 (by decide) (by decide)
  let c148 := cmpFact v' u 0 4 0 1 0 (by decide) (by decide)
  let c149 := cmpFact v' u 0 3 0 1 0 (by decide) (by decide)
  let c150 := cmpFact v' u 0 2 0 1 0 (by decide) (by decide)
  let c151 := cmpFact u v' 1 3 1 4 1 (by decide) (by decide)
  let c152 := cmpFact v' u 1 3 1 3 0 (by decide) (by decide)
  let c153 := cmpFact v' u 1 2 1 3 0 (by decide) (by decide)
  let c154 := cmpFact v' u 1 3 3 4 1 (by decide) (by decide)
  let c155 := cmpFact v' u 1 3 3 4 0 (by decide) (by decide)
  let c156 := cmpFact v' u 1 4 2 3 0 (by decide) (by decide)
  let c157 := cmpFact v' u 1 3 2 3 0 (by decide) (by decide)
  let c158 := cmpFact v' u 0 3 1 3 1 (by decide) (by decide)
  let c159 := cmpFact v' u 1 4 0 3 1 (by decide) (by decide)
  let c160 := cmpFact v' u 0 3 0 3 1 (by decide) (by decide)
  let c161 := cmpFact u v' 1 2 2 3 0 (by decide) (by decide)
  let c162 := cmpFact u v' 1 2 1 4 1 (by decide) (by decide)
  let c163 := cmpFact v' u 1 3 1 2 0 (by decide) (by decide)
  let c164 := cmpFact v' u 1 4 3 4 1 (by decide) (by decide)
  let c165 := cmpFact u v' 3 4 0 3 1 (by decide) (by decide)
  let c166 := cmpFact v' u 2 3 2 4 0 (by decide) (by decide)
  let c167 := cmpFact v' u 1 3 2 4 1 (by decide) (by decide)
  let c168 := cmpFact v' u 1 3 2 4 0 (by decide) (by decide)
  let c169 := cmpFact u v' 1 4 2 4 1 (by decide) (by decide)
  let c170 := cmpFact u v' 1 4 1 4 1 (by decide) (by decide)
  let c171 := cmpFact v' u 0 3 1 4 1 (by decide) (by decide)
  let c172 := cmpFact v' u 2 4 0 4 0 (by decide) (by decide)
  let c173 := cmpFact v' u 1 4 0 4 1 (by decide) (by decide)
  let c174 := cmpFact v' u 0 3 0 4 1 (by decide) (by decide)
  let c175 := cmpFact u v' 1 3 2 3 0 (by decide) (by decide)
  let c176 := cmpFact v' u 0 3 1 3 0 (by decide) (by decide)
  let c177 := cmpFact u v' 1 4 1 4 0 (by decide) (by decide)
  let c178 := cmpFact u v' 1 3 1 4 0 (by decide) (by decide)
  let c179 := cmpFact u v' 1 3 0 2 0 (by decide) (by decide)
  let c180 := cmpFact u v' 1 2 1 4 0 (by decide) (by decide)
  let c181 := cmpFact v' u 1 4 0 3 0 (by decide) (by decide)
  let c182 := cmpFact v' u 1 4 0 2 0 (by decide) (by decide)
  let c183 := cmpFact v' u 2 3 3 4 2 (by decide) (by decide)
  let c184 := cmpFact v' u 1 4 2 4 0 (by decide) (by decide)
  let c185 := cmpFact v' u 2 4 1 2 0 (by decide) (by decide)
  let c186 := cmpFact v' u 2 3 1 2 0 (by decide) (by decide)
  let c187 := cmpFact v' u 0 2 1 2 1 (by decide) (by decide)
  let c188 := cmpFact v' u 1 4 0 4 0 (by decide) (by decide)
  let c189 := cmpFact v' u 2 3 1 3 1 (by decide) (by decide)
  let c190 := cmpFact u v' 0 3 0 3 1 (by decide) (by decide)
  let c191 := cmpFact u v' 1 4 3 4 1 (by decide) (by decide)
  let c192 := cmpFact u v' 1 4 2 3 1 (by decide) (by decide)
  let c193 := cmpFact v' u 3 4 0 4 0 (by decide) (by decide)
  let c194 := cmpFact v' u 1 4 3 4 0 (by decide) (by decide)
  let c195 := cmpFact u v' 1 2 2 4 0 (by decide) (by decide)
  let c196 := cmpFact v' u 2 3 3 4 0 (by decide) (by decide)
  let c197 := cmpFact v' u 3 4 2 4 2 (by decide) (by decide)
  let c198 := cmpFact v' u 2 3 2 4 2 (by decide) (by decide)
  let c199 := cmpFact v' u 1 4 2 4 1 (by decide) (by decide)
  let c200 := cmpFact v' u 1 4 0 2 1 (by decide) (by decide)
  let c201 := cmpFact v' u 2 3 0 3 0 (by decide) (by decide)
  let c202 := cmpFact v' u 0 4 0 3 0 (by decide) (by decide)
  let c203 := cmpFact v' u 2 3 2 3 2 (by decide) (by decide)
  let c204 := cmpFact v' u 1 4 2 3 1 (by decide) (by decide)
  let c205 := cmpFact u v' 0 4 2 4 0 (by decide) (by decide)
  let c206 := cmpFact v' u 2 3 0 4 2 (by decide) (by decide)
  let c207 := cmpFact u v' 0 4 1 4 2 (by decide) (by decide)
  let c208 := cmpFact v' u 1 4 1 3 2 (by decide) (by decide)
  let c209 := cmpFact v' u 1 4 1 2 2 (by decide) (by decide)
  let c210 := cmpFact u v' 0 4 0 3 1 (by decide) (by decide)
  let c211 := cmpFact u v' 0 2 3 4 2 (by decide) (by decide)
  let c212 := cmpFact v' u 2 4 0 2 1 (by decide) (by decide)
  let c213 := cmpFact u v' 0 4 1 4 1 (by decide) (by decide)
  let c214 := cmpFact v' u 3 4 0 4 2 (by decide) (by decide)
  let c215 := cmpFact u v' 0 4 2 3 0 (by decide) (by decide)
  let c216 := cmpFact v' u 2 3 1 4 0 (by decide) (by decide)
  let c217 := cmpFact v' u 0 2 1 4 1 (by decide) (by decide)
  let c218 := cmpFact v' u 0 2 0 4 1 (by decide) (by decide)
  let c219 := cmpFact v' u 0 3 1 2 1 (by decide) (by decide)
  let c220 := cmpFact v' u 0 3 0 2 1 (by decide) (by decide)
  let c221 := cmpFact u v' 2 3 0 3 1 (by decide) (by decide)
  let c222 := cmpFact v' u 3 4 1 3 1 (by decide) (by decide)
  let c223 := cmpFact v' u 2 4 1 3 1 (by decide) (by decide)
  let c224 := cmpFact u v' 0 3 0 3 0 (by decide) (by decide)
  let c225 := cmpFact u v' 1 3 2 3 2 (by decide) (by decide)
  let c226 := cmpFact v' u 2 3 0 3 2 (by decide) (by decide)
  let c227 := cmpFact u v' 0 3 1 4 2 (by decide) (by decide)
  let c228 := cmpFact v' u 1 4 1 4 2 (by decide) (by decide)
  let c229 := cmpFact v' u 3 4 1 2 1 (by decide) (by decide)
  let c230 := cmpFact v' u 2 4 1 2 1 (by decide) (by decide)
  let c231 := cmpFact v' u 2 3 0 2 0 (by decide) (by decide)
  let c232 := cmpFact u v' 1 2 2 3 2 (by decide) (by decide)
  let c233 := cmpFact v' u 2 3 0 2 2 (by decide) (by decide)
  let c234 := cmpFact u v' 0 2 1 4 2 (by decide) (by decide)
  let c235 := cmpFact u v' 2 4 0 3 1 (by decide) (by decide)
  let c236 := cmpFact v' u 2 3 0 4 1 (by decide) (by decide)
  let c237 := cmpFact v' u 2 3 0 4 0 (by decide) (by decide)
  let c238 := cmpFact u v' 0 4 0 3 0 (by decide) (by decide)
  let c239 := cmpFact u v' 2 3 2 4 2 (by decide) (by decide)
  let c240 := cmpFact u v' 1 3 0 3 0 (by decide) (by decide)
  let c241 := cmpFact v' u 2 3 0 3 1 (by decide) (by decide)
  let c242 := cmpFact v' u 2 3 0 2 1 (by decide) (by decide)
  let c243 := cmpFact u v' 0 2 1 3 0 (by decide) (by decide)
  let c244 := cmpFact u v' 0 2 1 2 0 (by decide) (by decide)
  let c245 := cmpFact v' u 1 3 2 3 1 (by decide) (by decide)
  let c246 := cmpFact u v' 2 4 3 4 0 (by decide) (by decide)
  let c247 := cmpFact v' u 0 3 0 2 2 (by decide) (by decide)
  let c248 := cmpFact v' u 1 2 2 4 1 (by decide) (by decide)
  let c249 := cmpFact v' u 3 4 0 2 2 (by decide) (by decide)
  let c250 := cmpFact v' u 3 4 1 4 2 (by decide) (by decide)
  let c251 := cmpFact v' u 2 4 1 4 2 (by decide) (by decide)
  let c252 := cmpFact u v' 1 2 0 4 0 (by decide) (by decide)
  let c253 := cmpFact u v' 2 4 2 4 2 (by decide) (by decide)
  let c254 := cmpFact u v' 1 4 0 3 0 (by decide) (by decide)
  let c255 := cmpFact u v' 0 2 0 1 0 (by decide) (by decide)
  let c256 := crossFact v' 0 3 4 (by decide) (by decide) (by decide) (by decide)
  let c257 := cmpFact v' u 0 4 2 3 2 (by decide) (by decide)
  let c258 := cmpFact u v' 1 2 3 4 0 (by decide) (by decide)
  let c259 := cmpFact u v' 1 2 0 3 0 (by decide) (by decide)
  let c260 := cmpFact u v' 0 1 3 4 0 (by decide) (by decide)
  let c261 := cmpFact u v' 0 1 2 4 0 (by decide) (by decide)
  let c262 := cmpFact u v' 0 1 1 4 1 (by decide) (by decide)
  let c263 := cmpFact u v' 3 4 3 4 2 (by decide) (by decide)
  let c264 := cmpFact u v' 0 3 3 4 2 (by decide) (by decide)
  let c265 := cmpFact u v' 2 4 3 4 2 (by decide) (by decide)
  let c266 := cmpFact v' u 3 4 3 4 2 (by decide) (by decide)
  let c267 := cmpFact u v' 2 4 1 4 1 (by decide) (by decide)
  let c268 := cmpFact u v' 2 4 1 3 1 (by decide) (by decide)
  let c269 := cmpFact u v' 2 4 1 3 0 (by decide) (by decide)
  let c270 := cmpFact v' u 0 4 0 3 1 (by decide) (by decide)
  let c271 := cmpFact u v' 3 4 2 4 2 (by decide) (by decide)
  let c272 := cmpFact v' u 2 4 2 4 2 (by decide) (by decide)
  let c273 := cmpFact v' u 2 4 3 4 2 (by decide) (by decide)
  let c274 := cmpFact u v' 0 2 0 3 2 (by decide) (by decide)
  let c275 := cmpFact u v' 0 4 0 4 2 (by decide) (by decide)
  let c276 := cmpFact v' u 2 4 2 4 0 (by decide) (by decide)
  let c277 := cmpFact v' u 0 3 0 2 0 (by decide) (by decide)
  let c278 := cmpFact u v' 1 4 0 4 0 (by decide) (by decide)
  let c279 := cmpFact u v' 0 3 0 4 2 (by decide) (by decide)
  let c280 := cmpFact u v' 1 3 0 3 2 (by decide) (by decide)
  let c281 := cmpFact u v' 0 3 0 3 2 (by decide) (by decide)
  let c282 := cmpFact v' u 0 2 0 3 1 (by decide) (by decide)
  let c283 := cmpFact u v' 2 3 2 3 2 (by decide) (by decide)
  let c284 := cmpFact u v' 1 3 0 4 0 (by decide) (by decide)
  let c285 := cmpFact u v' 0 2 1 4 0 (by decide) (by decide)
  let c286 := cmpFact v' u 1 2 0 2 0 (by decide) (by decide)
  let c287 := cmpFact u v' 1 4 2 3 0 (by decide) (by decide)
  let c288 := cmpFact u v' 0 3 1 3 0 (by decide) (by decide)
  let c289 := cmpFact v' u 1 2 0 3 1 (by decide) (by decide)
  let c290 := cmpFact v' u 1 2 0 2 1 (by decide) (by decide)
  let c291 := extraFact u 1 0 3 0 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let c292 := cmpFact u v' 0 4 1 3 1 (by decide) (by decide)
  let c293 := cmpFact u v' 0 4 1 3 0 (by decide) (by decide)
  let c294 := cmpFact u v' 0 4 1 2 1 (by decide) (by decide)
  let c295 := cmpFact u v' 0 4 1 2 0 (by decide) (by decide)
  let c296 := cmpFact u v' 0 3 1 2 1 (by decide) (by decide)
  let c297 := cmpFact u v' 1 3 2 4 0 (by decide) (by decide)
  let c298 := crossFact v' 0 2 4 (by decide) (by decide) (by decide) (by decide)
  let c299 := cmpFact v' u 2 4 2 3 2 (by decide) (by decide)
  let c300 := cmpFact u v' 2 3 1 2 1 (by decide) (by decide)
  let c301 := cmpFact v' u 1 2 2 4 0 (by decide) (by decide)
  let c302 := cmpFact v' u 3 4 2 3 2 (by decide) (by decide)
  let c303 := cmpFact v' u 1 3 1 2 1 (by decide) (by decide)
  let c304 := cmpFact v' u 1 3 0 2 1 (by decide) (by decide)
  let c305 := cmpFact v' u 2 4 0 3 2 (by decide) (by decide)
  let c306 := cmpFact u v' 2 3 1 3 0 (by decide) (by decide)
  let c307 := cmpFact v' u 1 3 1 3 1 (by decide) (by decide)
  let c308 := cmpFact v' u 1 3 0 3 1 (by decide) (by decide)
  let c309 := cmpFact u v' 2 3 1 4 0 (by decide) (by decide)
  let c310 := cmpFact v' u 1 3 1 4 1 (by decide) (by decide)
  let c311 := cmpFact v' u 1 3 0 4 1 (by decide) (by decide)
  let c312 := cmpFact v' u 1 3 0 2 0 (by decide) (by decide)
  let c313 := cmpFact v' u 2 3 1 3 2 (by decide) (by decide)
  let c314 := cmpFact u v' 1 3 1 3 0 (by decide) (by decide)
  let c315 := cmpFact u v' 1 2 1 3 0 (by decide) (by decide)
  let c316 := cmpFact v' u 1 3 0 4 0 (by decide) (by decide)
  let c317 := cmpFact v' u 1 3 0 3 0 (by decide) (by decide)
  let c318 := cmpFact v' u 2 3 1 4 2 (by decide) (by decide)
  let c319 := cmpFact v' u 1 2 1 4 1 (by decide) (by decide)
  let c320 := cmpFact v' u 1 2 1 4 0 (by decide) (by decide)
  let c321 := cmpFact u v' 1 4 1 3 0 (by decide) (by decide)
  let c322 := cmpFact v' u 1 2 1 3 2 (by decide) (by decide)
  let c323 := cmpFact v' u 1 2 1 2 0 (by decide) (by decide)
  let c324 := cmpFact v' u 3 4 0 2 1 (by decide) (by decide)
  let c325 := cmpFact u v' 0 4 1 3 2 (by decide) (by decide)
  let c326 := cmpFact v' u 1 3 1 3 2 (by decide) (by decide)
  let c327 := cmpFact v' u 1 3 1 2 2 (by decide) (by decide)
  let c328 := cmpFact v' u 2 3 1 2 2 (by decide) (by decide)
  let c329 := cmpFact v' u 1 2 1 4 2 (by decide) (by decide)
  let c330 := cmpFact u v' 3 4 1 4 0 (by decide) (by decide)
  let c331 := cmpFact u v' 3 4 1 4 2 (by decide) (by decide)
  let c332 := cmpFact u v' 2 3 1 3 1 (by decide) (by decide)
  let c333 := cmpFact u v' 0 3 1 3 2 (by decide) (by decide)
  let c334 := cmpFact v' u 1 3 1 4 2 (by decide) (by decide)
  let c335 := cmpFact u v' 0 2 1 3 2 (by decide) (by decide)
  let c336 := cmpFact u v' 1 3 3 4 0 (by decide) (by decide)
  let c337 := cmpFact u v' 3 4 1 3 0 (by decide) (by decide)
  let c338 := cmpFact u v' 1 4 3 4 0 (by decide) (by decide)
  let c339 := cmpFact u v' 0 3 1 2 0 (by decide) (by decide)
  let c340 := cmpFact v' u 1 2 0 3 0 (by decide) (by decide)
  let c341 := cmpFact v' u 0 3 2 3 2 (by decide) (by decide)
  let c342 := cmpFact u v' 2 3 1 4 2 (by decide) (by decide)
  let c343 := cmpFact u v' 0 1 2 3 0 (by decide) (by decide)
  let c344 := cmpFact u v' 0 1 1 3 1 (by decide) (by decide)
  let c345 := cmpFact v' u 0 4 0 4 0 (by decide) (by decide)
  let c346 := cmpFact v' u 0 3 0 3 0 (by decide) (by decide)
  let c347 := cmpFact u v' 3 4 1 3 2 (by decide) (by decide)
  let c348 := cmpFact v' u 1 3 2 4 2 (by decide) (by decide)
  let c349 := cmpFact v' u 1 4 2 4 2 (by decide) (by decide)
  let c350 := extraFact v' 0 1 2 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let c351 := extraFact v' 0 1 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let c352 := cmpFact v' u 0 4 0 2 0 (by decide) (by decide)
  let c353 := cmpFact v' u 0 4 0 2 2 (by decide) (by decide)
  let c354 := cmpFact v' u 1 2 0 4 1 (by decide) (by decide)
  let c355 := cmpFact u v' 1 4 1 3 2 (by decide) (by decide)
  let c356 := cmpFact u v' 1 3 1 3 2 (by decide) (by decide)
  let c357 := cmpFact u v' 1 4 1 2 0 (by decide) (by decide)
  let c358 := cmpFact u v' 1 3 1 2 0 (by decide) (by decide)
  let c359 := crossFact v' 1 2 4 (by decide) (by decide) (by decide) (by decide)
  let c360 := crossFact v' 1 2 3 (by decide) (by decide) (by decide) (by decide)
  let c361 := cmpFact v' u 0 1 1 4 1 (by decide) (by decide)
  let c362 := cmpFact u v' 3 4 1 2 1 (by decide) (by decide)
  let c363 := cmpFact v' u 0 3 0 4 0 (by decide) (by decide)
  let c364 := extraFact v' 1 0 4 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let c365 := extraFact v' 1 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let c366 := cmpFact u v' 1 4 0 2 1 (by decide) (by decide)
  let c367 := cmpFact u v' 1 4 0 2 0 (by decide) (by decide)
  let c368 := extraFact u 1 1 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let c369 := cmpFact v' u 1 4 1 3 0 (by decide) (by decide)
  let c370 := cmpFact v' u 1 4 1 2 0 (by decide) (by decide)
  let c371 := cmpFact v' u 3 4 0 4 1 (by decide) (by decide)
  let c372 := cmpFact u v' 1 2 3 4 2 (by decide) (by decide)
  let c373 := cmpFact u v' 0 4 3 4 0 (by decide) (by decide)
  let c374 := cmpFact v' u 0 4 0 3 2 (by decide) (by decide)
  let c375 := cmpFact u v' 3 4 1 4 1 (by decide) (by decide)
  let c376 := cmpFact u v' 3 4 1 3 1 (by decide) (by decide)
  let c377 := cmpFact v' u 2 4 1 4 1 (by decide) (by decide)
  let c378 := cmpFact v' u 2 3 1 4 1 (by decide) (by decide)
  let c379 := cmpFact v' u 0 4 0 4 2 (by decide) (by decide)
  let c380 := cmpFact u v' 1 4 1 2 2 (by decide) (by decide)
  let c381 := cmpFact v' u 3 4 0 3 1 (by decide) (by decide)
  let c382 := cmpFact u v' 0 3 3 4 0 (by decide) (by decide)
  let c383 := cmpFact v' u 2 4 0 4 2 (by decide) (by decide)
  let c384 := cmpFact u v' 0 3 1 4 1 (by decide) (by decide)
  let c385 := cmpFact u v' 0 3 1 3 1 (by decide) (by decide)
  let c386 := extraFact u 1 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let c387 := cmpFact u v' 1 2 0 1 1 (by decide) (by decide)
  let c388 := cmpFact v' u 0 1 1 3 1 (by decide) (by decide)
  let c389 := crossFact v' 0 2 3 (by decide) (by decide) (by decide) (by decide)
  let c390 := cmpFact v' u 0 4 1 2 0 (by decide) (by decide)
  let c391 := cmpFact v' u 3 4 1 4 1 (by decide) (by decide)
  let c392 := cmpFact v' u 1 4 0 1 1 (by decide) (by decide)
  let c393 := cmpFact v' u 1 3 0 1 1 (by decide) (by decide)
  let c394 := cmpFact v' u 1 2 0 1 1 (by decide) (by decide)
  let c395 := cmpFact u v' 0 1 0 4 0 (by decide) (by decide)
  let c396 := cmpFact u v' 0 1 0 3 0 (by decide) (by decide)
  let c397 := cmpFact v' u 3 4 0 3 2 (by decide) (by decide)
  let c398 := cmpFact u v' 2 3 1 4 1 (by decide) (by decide)
  let c399 := cmpFact u v' 2 4 1 4 2 (by decide) (by decide)
  let c400 := cmpFact u v' 2 4 1 3 2 (by decide) (by decide)
  let c401 := cmpFact u v' 2 3 1 3 2 (by decide) (by decide)
  let c402 := cmpFact u v' 1 2 1 3 1 (by decide) (by decide)
  let c403 := cmpFact u v' 2 4 1 2 0 (by decide) (by decide)
  let c404 := cmpFact u v' 2 3 1 2 0 (by decide) (by decide)
  let c405 := cmpFact u v' 1 4 1 2 1 (by decide) (by decide)
  let c406 := cmpFact u v' 1 3 1 2 1 (by decide) (by decide)
  let c407 := cmpFact v' u 1 2 1 2 1 (by decide) (by decide)
  let c408 := cmpFact u v' 1 4 2 4 0 (by decide) (by decide)
  let c409 := cmpFact u v' 1 2 1 2 1 (by decide) (by decide)
  let c410 := cmpFact u v' 1 2 1 2 0 (by decide) (by decide)
  let c411 := cmpFact u v' 1 3 1 3 1 (by decide) (by decide)
  let c412 := cmpFact u v' 3 4 1 2 0 (by decide) (by decide)
  let c413 := cmpFact v' u 1 2 1 3 1 (by decide) (by decide)
  let c414 := cmpFact u v' 0 2 1 2 1 (by decide) (by decide)
  let c415 := cmpFact u v' 0 3 2 4 2 (by decide) (by decide)
  let c416 := cmpFact u v' 0 3 2 3 2 (by decide) (by decide)
  let c417 := cmpFact u v' 2 4 1 4 0 (by decide) (by decide)
  let c418 := cmpFact v' u 0 3 3 4 2 (by decide) (by decide)
  let c419 := cmpFact v' u 1 2 0 4 0 (by decide) (by decide)
  let c420 := crossFact u 0 3 4 (by decide) (by decide) (by decide) (by decide)
  let c421 := crossFact u 0 2 4 (by decide) (by decide) (by decide) (by decide)
  let c422 := crossFact u 0 2 3 (by decide) (by decide) (by decide) (by decide)
  let c423 := cmpFact u v' 0 1 1 2 1 (by decide) (by decide)
  let c424 := extraFact u 0 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let c425 := cmpFact u v' 1 3 0 4 1 (by decide) (by decide)
  let c426 := cmpFact u v' 1 3 0 2 1 (by decide) (by decide)
  let c427 := extraFact v' 0 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let c428 := cmpFact u v' 0 2 1 4 1 (by decide) (by decide)
  let c429 := extraFact u 1 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let c430 := extraFact u 0 0 3 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let c431 := cmpFact u v' 1 4 0 4 1 (by decide) (by decide)
  let c432 := cmpFact v' u 0 4 1 3 0 (by decide) (by decide)
  let c433 := extraFact u 1 0 3 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let c434 := cmpFact v' u 1 4 1 4 0 (by decide) (by decide)
  let c435 := cmpFact v' u 1 3 1 4 0 (by decide) (by decide)
  let c436 := extraFact u 0 0 2 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let c437 := cmpFact u v' 1 4 1 4 2 (by decide) (by decide)
  let c438 := cmpFact u v' 2 4 2 4 1 (by decide) (by decide)
  let c439 := cmpFact v' u 0 2 2 3 2 (by decide) (by decide)
  let c440 := extraFact u 1 0 2 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let c441 := cmpFact u v' 0 4 1 4 0 (by decide) (by decide)
  let c442 := cmpFact u v' 1 3 0 3 1 (by decide) (by decide)
  let c443 := cmpFact v' u 0 2 0 3 2 (by decide) (by decide)
  let c444 := cmpFact u v' 0 2 1 3 1 (by decide) (by decide)
  let c445 := cmpFact v' u 1 2 1 2 2 (by decide) (by decide)
  let c446 := cmpFact u v' 1 4 0 3 1 (by decide) (by decide)
  let c447 := cmpFact v' u 0 2 0 4 2 (by decide) (by decide)
  let c448 := cmpFact u v' 2 3 3 4 2 (by decide) (by decide)
  let c449 := extraFact v' 0 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let c450 := cmpFact u v' 0 2 0 2 2 (by decide) (by decide)
  let c451 := cmpFact u v' 0 3 0 2 2 (by decide) (by decide)
  let c452 := cmpFact u v' 0 1 0 2 0 (by decide) (by decide)
  let c453 := cmpFact v' u 2 3 1 2 1 (by decide) (by decide)
  let c454 := cmpFact u v' 0 3 0 4 0 (by decide) (by decide)
  let c455 := cmpFact v' u 1 4 1 2 1 (by decide) (by decide)
  let c456 := cmpFact u v' 2 3 0 3 2 (by decide) (by decide)
  let c457 := passFact u v' 0 1 (by decide) (by decide) (by decide)
  let c458 := extraFact v' 1 0 3 0 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let c459 := cmpFact v' u 0 4 1 3 1 (by decide) (by decide)
  let c460 := cmpFact u v' 1 3 0 1 1 (by decide) (by decide)
  let c461 := cmpFact v' u 0 4 1 2 1 (by decide) (by decide)
  let c462 := cmpFact v' u 0 4 1 4 1 (by decide) (by decide)
  let c463 := cmpFact u v' 0 4 3 4 2 (by decide) (by decide)
  let c464 := cmpFact v' u 0 4 0 2 1 (by decide) (by decide)
  let c465 := cmpFact v' u 1 4 1 4 1 (by decide) (by decide)
  let c466 := crossFact v' 1 3 4 (by decide) (by decide) (by decide) (by decide)
  let c467 := extraFact v' 0 0 3 0 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let c468 := cmpFact v' u 0 1 0 4 0 (by decide) (by decide)
  let c469 := cmpFact u v' 0 3 0 1 0 (by decide) (by decide)
  let c470 := passFact u v' 1 0 (by decide) (by decide) (by decide)
  let c471 := extraFact v' 1 1 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let c472 := cmpFact u v' 1 2 0 3 1 (by decide) (by decide)
  let c473 := cmpFact v' u 0 3 1 4 2 (by decide) (by decide)
  let c474 := cmpFact v' u 0 1 0 3 0 (by decide) (by decide)
  let c475 := cmpFact u v' 0 3 1 4 0 (by decide) (by decide)
  let c476 := cmpFact u v' 2 3 1 2 2 (by decide) (by decide)
  let c477 := cmpFact v' u 0 1 0 2 0 (by decide) (by decide)
  let c478 := cmpFact v' u 0 1 3 4 0 (by decide) (by decide)
  let c479 := cmpFact u v' 2 4 0 1 0 (by decide) (by decide)
  let c480 := cmpFact v' u 0 1 2 3 0 (by decide) (by decide)
  let c481 := cmpFact v' u 0 1 1 2 1 (by decide) (by decide)
  let c482 := cmpFact u v' 3 4 2 3 2 (by decide) (by decide)
  let c483 := extraFact v' 0 0 4 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let c484 := cmpFact u v' 0 4 2 3 2 (by decide) (by decide)
  let c485 := cmpFact u v' 1 3 1 2 2 (by decide) (by decide)
  let c486 := cmpFact u v' 1 2 0 2 1 (by decide) (by decide)
  let c487 := cmpFact v' u 1 3 0 4 2 (by decide) (by decide)
  let c488 := cmpFact u v' 0 4 0 1 0 (by decide) (by decide)
  let c489 := cmpFact v' u 1 3 0 2 2 (by decide) (by decide)
  let c490 := cmpFact v' u 1 4 0 4 2 (by decide) (by decide)
  let c491 := cmpFact v' u 0 4 1 4 2 (by decide) (by decide)
  let c492 := extraFact v' 1 1 2 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let c493 := extraFact u 1 0 4 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let c494 := cmpFact u v' 1 2 0 4 1 (by decide) (by decide)
  let c495 := cmpFact v' u 1 3 2 3 2 (by decide) (by decide)
  let c496 := cmpFact v' u 1 3 0 3 2 (by decide) (by decide)
  let c497 := cmpFact v' u 0 3 1 3 2 (by decide) (by decide)
  let c498 := cmpFact v' u 1 4 2 3 2 (by decide) (by decide)
  let c499 := cmpFact u v' 1 4 0 1 1 (by decide) (by decide)
  let c500 := cmpFact v' u 0 4 1 3 2 (by decide) (by decide)
  let c501 := cmpFact u v' 1 2 1 3 2 (by decide) (by decide)
  let c502 := cmpFact v' u 1 4 0 3 2 (by decide) (by decide)
  let c503 := extraFact v' 0 0 3 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let c504 := cmpFact v' u 1 4 0 2 2 (by decide) (by decide)
  let c505 := cmpFact v' u 0 3 1 2 2 (by decide) (by decide)
  let c506 := cmpFact v' u 0 4 1 2 2 (by decide) (by decide)
  let c507 := cmpFact v' u 2 4 0 4 1 (by decide) (by decide)
  let c508 := cmpFact v' u 0 3 1 4 0 (by decide) (by decide)
  let c509 := extraFact u 1 1 2 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let c510 := cmpFact v' u 2 4 0 3 1 (by decide) (by decide)
  let c511 := extraFact u 0 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let c512 := cmpFact v' u 0 2 0 2 2 (by decide) (by decide)
  let c513 := cmpFact v' u 1 4 1 3 1 (by decide) (by decide)
  let c514 := cmpFact u v' 1 2 1 2 2 (by decide) (by decide)
  let c515 := cmpFact v' u 0 2 3 4 2 (by decide) (by decide)
  let c516 := cmpFact v' u 0 2 2 4 2 (by decide) (by decide)
  let c517 := extraFact u 0 1 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let c518 := extraFact v' 0 0 2 0 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let c519 := cmpFact v' u 0 4 1 4 0 (by decide) (by decide)
  let c520 := extraFact v' 1 0 4 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let c521 := cmpFact u v' 0 4 0 3 2 (by decide) (by decide)
  let c522 := cmpFact u v' 0 4 2 4 2 (by decide) (by decide)
  let c523 := cmpFact u v' 2 4 0 4 1 (by decide) (by decide)
  let c524 := extraFact u 0 0 4 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let c525 := cmpFact v' u 1 2 0 2 2 (by decide) (by decide)
  let c526 := extraFact u 0 1 2 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let c527 := cmpFact u v' 1 2 1 4 2 (by decide) (by decide)
  let c528 := extraFact u 0 0 2 0 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let c529 := extraFact u 0 0 3 0 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let c530 := extraFact v' 1 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let c531 := cmpFact u v' 0 4 0 2 2 (by decide) (by decide)
  let c532 := cmpFact u v' 1 4 1 3 1 (by decide) (by decide)
  let c533 := extraFact v' 0 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let c534 := extraFact u 0 0 4 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let c535 := cmpFact u v' 1 4 2 3 2 (by decide) (by decide)
  let c536 := extraFact v' 1 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let c537 := cmpFact v' u 1 3 3 4 2 (by decide) (by decide)
  let c538 := extraFact u 1 0 4 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let c539 := cmpFact u v' 1 3 1 4 2 (by decide) (by decide)
  let c540 := extraFact v' 1 0 2 0 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let c541 := cmpFact u v' 1 4 2 4 2 (by decide) (by decide)
  let c542 := extraFact v' 0 0 4 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let c543 := extraFact u 1 0 2 0 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let c544 := extraFact v' 1 0 3 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let c545 := extraFact u 0 0 4 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let c546 := cmpFact u v' 2 3 0 2 2 (by decide) (by decide)
  let c547 := cmpFact u v' 0 3 0 4 1 (by decide) (by decide)
  let c548 := cmpFact u v' 2 4 1 2 2 (by decide) (by decide)
  let c549 := cmpFact u v' 2 4 0 2 2 (by decide) (by decide)
  let c550 := cmpFact v' u 0 2 1 2 2 (by decide) (by decide)
  let c551 := extraFact u 0 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let c552 := cmpFact v' u 1 2 3 4 2 (by decide) (by decide)
  let c553 := cmpFact u v' 3 4 0 2 2 (by decide) (by decide)
  let c554 := cmpFact v' u 0 2 1 4 2 (by decide) (by decide)
  let c555 := cmpFact v' u 0 2 1 3 2 (by decide) (by decide)
  let c556 := cmpFact v' u 1 2 2 3 2 (by decide) (by decide)
  let c557 := cmpFact v' u 1 2 0 3 2 (by decide) (by decide)
  let c558 := cmpFact u v' 2 3 0 4 2 (by decide) (by decide)
  let c559 := extraFact v' 1 1 3 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let c560 := extraFact v' 1 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let c561 := cmpFact u v' 3 4 1 2 2 (by decide) (by decide)
  let c562 := extraFact u 0 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let c563 := extraFact u 0 0 3 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let c564 := extraFact u 1 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let c565 := extraFact v' 0 1 3 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let c566 := extraFact v' 0 0 4 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let c567 := extraFact u 1 0 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let c568 := extraFact u 1 0 3 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let c569 := extraFact u 1 0 4 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let c570 := extraFact v' 0 0 3 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let c571 := cmpFact u v' 3 4 0 1 2 (by decide) (by decide)
  let c572 := cmpFact u v' 2 4 0 1 2 (by decide) (by decide)
  let c573 := cmpFact u v' 2 3 0 1 2 (by decide) (by decide)
  let c574 := cmpFact u v' 1 4 0 1 0 (by decide) (by decide)
  let c575 := cmpFact u v' 1 3 0 1 0 (by decide) (by decide)
  let c576 := cmpFact u v' 1 2 0 1 0 (by decide) (by decide)
  let c577 := cmpFact u v' 0 4 0 1 2 (by decide) (by decide)
  let c578 := cmpFact u v' 0 3 0 1 2 (by decide) (by decide)
  let c579 := cmpFact u v' 0 2 0 1 2 (by decide) (by decide)
  let c580 := cmpFact v' u 3 4 0 1 2 (by decide) (by decide)
  let c581 := cmpFact v' u 2 4 0 1 2 (by decide) (by decide)
  let c582 := cmpFact v' u 2 3 0 1 2 (by decide) (by decide)
  let c583 := cmpFact v' u 1 4 0 1 0 (by decide) (by decide)
  let c584 := cmpFact v' u 1 3 0 1 0 (by decide) (by decide)
  let c585 := cmpFact v' u 1 2 0 1 0 (by decide) (by decide)
  let c586 := cmpFact v' u 0 4 0 1 2 (by decide) (by decide)
  let c587 := cmpFact v' u 0 3 0 1 2 (by decide) (by decide)
  let c588 := cmpFact v' u 0 2 0 1 2 (by decide) (by decide)
  let c589 := orderFact v' k
  let c590 := orderFact u h

  by
    -- The postfix certificate encodes only the leaves above and binary eliminations. aA to yO
    -- are leaf numbers in base 24, and A to T are direction numbers. Here we only assemble the
    -- Lean proof term; the empty clause is checked by the kernel.
    run_tac Lean.Elab.Tactic.withMainContext do
      let ctx ← Lean.getLCtx
      let some op := ctx.findFromUserName? `R | throwError "missing operation"
      let mut vars : Array Lean.Expr := #[]
      for i in [:591] do
        let some d := ctx.findFromUserName? (Lean.Name.mkSimple ("c" ++ toString i)) |
          throwError "missing premise"
        vars := vars.push d.toExpr
      let mut stk : Array Lean.Expr := #[]
      let mut pending := 0
      let trace := "aAaBJaCJaDOaENaFIaGIaHNaINaJMaKMaLaMBaNSaORaPJaQJaRNaSIaTSaURaINaVMaWKHaXbABbBNaBJaCJbCMaSIbDRbENaKM
aWKHbFaXBbGBbHRaBJbITaURbENHbJbKCbLCbMTbNSbHRaBJaQJbOTbPSaURbENaVMHbQbKCbRTbNSaBJaQJbSTbPSbENaVMHbTO
bUJbVIbWObXHcACcBBcCBbJcDCcECbITaTSbDRcFcGDcHDcITcJIcKIcLScMScNRcORHaLaMBaNSaORcPJaPJaTSaURaHNaINHcQ
cECcRSaNJaCJbPSbDRaJMaKMHcSJcTIcUHcVHcWDcXDdACcACcCBLbEaVHaWHaENdBNdCMdDMaSKdEaXBdFTcPRaCJdGTdHTaGMI
bFdIBaXBdJTaNSaPJdKRaFNIaPdLJdMMdNJaFNaGMaSKIaPaCJaFNaGMIdOJcSJbVIdPHcBBcCBLaPaCJaHNaINaJMaKMcPdLJdC
MaSIaURaVMaWKHaNdQJaENaSIbPSbENaWKHdRdSIbENaVMHdOJcSJdTIcTIbXHLbFdUBbGBdVSdWRaFIaGIbITcLScMScNRcORaH
NaINaJMaKMbJbKCbLCdETdXSaXBbHRaQJbOTcMSaURaVMHbQcECbFTdIBaXBbNSaBJbSTbDRbENHbFaXBbGBbHRaQJbITaURaVMH
bJbKCbLCbMTbNSbHRaBJaQJbOTbPSaURbENaVMHbQbKCbRTbNSaBJaQJbSTbPSbENaVMHeAJeBIbXHdACcACcBBcCBLaObTJaBJd
WRaDOaENaFIaGIbDRaHNaINaJMaKMbNaBJdVSaENaGIcLSaHNaJMaKMHeCeDFdGTeEIdWRaFIaURaHNaINHeFeGBeHNaCJdVSaEN
aGIbPSaINaJMaKMHeAJbVIeIObWOcUHcVHeJFeKBLeLeMEeNMcITaFIaGIcFDbRTdQNeONdLMdMMeMePMeLEbFBeQBdFTaQMJeRe
SGeTTeUSeVFdJTaNSaORJeLeMEeWMbITbEHaVHbJCbRTaBNaQMJbUJeBIdPHeXGfAFfBEfCDfDCfEBLaAaBJaCJaDOaENaFIaGIa
HNaINaJMaKMaMfFBeGBaORaPJdQNaQJaRNaSIaURfGNaVMaWKHfHeFBaXBbGBdFTcRScPRaBJaCJbCMaSIbSTbPSbDRbENaKMaWK
HbFfFBeGBdQNaQJbITbENaVMHcFfIDfJDdQNaQJfKTbENaVMHbTObUJbVIbWObXHfCDeKBLaObTJaBJdWRaDOaENaFIaGIbDRaHN
aINaJMaKMbNaBJdVSaENaGIcLSaHNaJMaKMHeCeDFdGTeEIdWRaFIaURaHNaINHeFeGBeHNaCJdVSaENaGIbPSaINaJMaKMHeAJb
VIeIObWOcUHcVHfAFeKBLeCfLFfMSfNEbRTbNSfOSbHRfPfQFfRTfNEdFTbMTcRScPRJeTeVFfSTfTEdJTaNSaORJeReSGeTTfUF
fMSfNEbRTaNScPRJeLfTEfNEdFTaNScPRJbUJeXGfAFfVELfWJfXIgAHgBTgCSgDRgENgFMgGLgHgIFgJFgKPgLPaAOdLJgMQgNP
aVHfQgHFgOFcQSgPQgQCMgRgSEgTEgUQgKPgVJaQJgWRgXPhAPaGIaURaKHMhBhCGhDGhEShFQhGDMeCeVFhHFgHFbQTcECcKRdD
IcORgMQaVHMhIMbTObUJbVIbWObXHhJGhKFhLFhMEcWDcXDhNQdACcAChOQcBBcCBeCfQFeVFgHFbQTcECaNShPRgUJcSJhQQdTI
cTIgMQcUHcVHhKFhRShSRhMEhTEhUQcWDcXDhNQdACcACLbQcECeCThVRgJFaAOgHFgUJbTOcSJhQQdTIcTIgMQbWOcUHcVHhKFh
NQdACcAChOQcBBcCBLgHgOFgPQhWMeCgHFbQTgPQChXhBGiAGiBThEScHDcERChCGbLCiCQdOJcSJhJGeDRhKFeJFhUQcWDcXDcA
ChOQcBBcCBLeLfTEiDEiBTcHDaNSiERgUJiFTcJSiGRiHIgSEeCfQFeVFgHFbQTcQScECaXRiIBQeLfTEiDEiBThEScHDdJTaNSa
ORgUJgSEQhXhBGiAGiBThEScHDcERgPCQiJiKCaXRbABaFNbENiGRiHIgMHQhCGiCQdOJcSJbVIhJGhKFhMEcWDcXDhNQdACcACh
OQcBBcCBLeTeVFbQTcQCbPSiLRiMHiNSiORiPDhNCiCQdOJcSJhQQdTIcTIcVHiQQfAFiRQfVEcXDLhChDGhFQiSMhXhCGiBThFQ
DiTiUBdXSaXBbSTbPSiMHaVHiNScHRiVQiSMDiWTiXDcVHjARhJGjBGjCDhNQdACcAChOQcBBcCBLfQeDFgHFcQSiJCdWRgWRaGI
bDRgMQaJHfTgSEjDEdXSiIQjEBMbHaQJdWRaGIcNRjFHMhBhCGhDGhEShFQhGDMeCfQFeVFgHFbQTcQScECbDRgMQaJHMeMMeAJe
BIbXHhJGhKFhMEfBEcWDcXDhNQdACcAChOQcBBcCBLbIaTHbDHjGTjHSfLShKFfRTfMSfNEiJRhNQeChIFbQTjIMChKhIFhNQjIM
CfPTjJFjKRjLCcUHcVHjMQeXGeJFiRQfVEcACLbOcMHgMHeTTeUSeVFjNTjOShRShMEjPRhOQeLeMEdETePMBhMeMEhOQePMBfST
jQEjRRjSBjMQeXGiQQfAFhTEcCBLeEjTIaGIbDRaJHjURjVRjWDjXjFHaVHfQSkAFhRSgREkBRiJRjICMcKdDIaURaKHkCRjPReP
BMhOkDBkEBgXPaGIgMQkFPgNPeIOaJHMbMiCJkGTiHIaGIbOTiMQgMQjFHaVHMeCeDFbQTiJChNCiCQaQJcKRdDIaURaKHMkHMjS
BbTOcSJbVIbWObXHiQQfAFiRQfVEfCDfDCeKBLeLhSEdETbGRkEBeIOiMHhOBiCQdOJcSJhQQkIOdTIcTIbWOcVHiQQfAFiRQfVE
LbQcQCkJTaLSaXBbSTbPSiMHiARhJGhNCbMfOJiCJkKTkLSiAGjGTfPTjHSfLSeVRhKFQbQcQCkJTaXBcJSiHIbSTbPSbDRiMHhN
CQbQcQCkJTaLSaXBbSTbPSbDRiMHhNCQhSkMEbGRkEBaBNkIOaFNiCJiHIQhOBbVIgMQeIObWOcUHcVHeXGiQQfAFfVELkNjTIaG
IhBSkOGhRSgREjURjVRjWDjXjFHaVHfQSkAFhRSgREkBRiJRjICMdXkPBkQKbRTaBJaQJkRNaKHkSTfTSkMNkTEePBMfQeVFhHFc
QSbLChNCiCQaQJdWRaGIcNRcORaVHMcPdMJdWRaGIcNRaVHMbQcQCeTTeUSeVFhNCaORiCQdLJMkHMjSBbUJeBIdPHeXGiQQfAFi
RQfVEfCDfDCeKBLkUTkVSgDRkWQgFMgGLAaNhEScHDkXJaCJiFTaGIbOTcLScNRaJMaKMlAiJCdJTaORaPJaQJaRNaSIfKTaURaI
NaVMaWKHaXbABeHNaCJbCMaSIbDRbENaKMaWKHlBcJIhEScHDlCTaQJdSIbITbPSaURaVMHlDlEIlFIiCQgKPgLPaQJaSIiMQgMQ
gNPaVMaWKHiBcHDlCTaQJbSTaURaVMHbUJbVIbXHcWDcXDdACcACcBBcCBaBlGNiKNkXJbQTcECaCJbOTbDRaHNaJMaKMaNhEScH
DkXJaCJiFTcKIbOTcLScNRcORaJMaKMHiBcHDdJTlHJcPJlISeEIfKTcMSaURHcQcEClJSaCJbPSbDRaJMaKMHbUJcTIcUHcVHcW
DcXDdACcACLbSaVHaWHlCTcPJdHTdWRgWRdCMdDMaSKdEaXBdFTcPRaCJdGTdHTaGMIbFdIBiBThEScHDaXBkGTcJSdKRIbAlKBe
ONdMMdNJaFNaGMaSKIaXbABcPReONaCJaFNaGMIdOJcSJbVIdPHcWDcXDcBBcCBLkXaCJiFTcKIbOTcNRcORaJMaKMcPdLJdCMaS
IaURaVMaWKHiDhSEiORlLDaNSgUJgWRlDQlEIaENaSIbPSgMQkFPgNPbENaWKHlJbHJlMScKRdSIbPSaURaVMHiCQgLPdOJcSJdT
IcTIbXHfVEcXDLlNaQMbGBbHJdWRaGIcNRcORaJMaKMbJbKCbLCdETdXSaXBbHRaQJfKTbOTcMSaURaVMHcFcGDiNDbQTcQScECb
STbPSbDRHlKaGMbGBbHRaQJeEIaURaVMHeAJeBIbXHcXDdACcACcBBcCBLfNkMEaENaGIbDRaHNaINaJMaKMiAlOGaENaGIcNRaH
NaINaJMaKMHeCeDFfSTjQEbLRlPCaRNhWCeEIfKTbOTaURaHNaINjFMHcJcKIfTSfNEgREbHRaQJaSIcMSaURaVMaWKHfNkMEeHN
aCJaENaGIbDRaINaJMaKMHfPlQFeLThSEjKRlRCjTMaGIaSIbSTcORaJMaKMaWKHeAJbVIcUHcVHeXGeJFfVElSCLePaVMjPBdWR
aGIlTHbHRiERdLMdMMhXjAGfSThSEcNRaVHdFTbMTcPRaQMJeReSGeTTeUSeVFdJTaNSaORJePaGMjPBdWIcNRaVHcPRaQMJbUJe
BIdPHeXGfAFhTEfEBLeVlUFhSRkMEaENaGIcORaHNaINaJMaKMeDlUFaORaPJdQNaQJaRNaSIaURfGNaVMaWKHfPfLFfRTfMSfNE
bSTbPSbDRHeDlUFfNRkMEdQNaQJaURbENaVMHbUJbVIbXHfAFfVELlVkDBiMQkFPeIHlWBhBiAGlXGcQSiJRmACdXSjPRkDBcLSc
NRkFPeIHmBCmCBOdRdSIlONeWMmDCaHNaJMiAGiVDmEDmFDcNRiMQkFPeIHmGDmHDmICOlMgWImJSeDFfNRfTEiDEmKSlISaSIaW
KkPKmLSiLRmMHkEBOiCQgLPdOJcSJhQQhAPkIOmNOdTIcTIbXHeXGfAFfVEfCDfDCeKBLfNkMEaENaGIbDRaHNaINaJMaKMeVlUF
hSRkMEaENaGIcORaHNaINaJMaKMHaFlONlBIkKTiAGeEIfKTaURaINHfNkMEeHNaCJaENaGIbDRaINaJMaKMHfPfLFfRTfMSfNEb
STbPSbDRHeAJbVIcUHcVHeXGfAFfVELdEjPBkPBkQKcITkGIdWRaGIbOTbPHlTHfRTfMSfNEbMTbNSbHRiERdLMdMMhXjAGfSThS
EcNRaVHdFTbMTcPRaQMJeReSGeTTeUSeVFdJTaNSaORJdEjPBkPBkQKmOTcNRaVHfRTfNEbRTcPRaQMJmOaVHfRTfNEdJTcPRaQM
JbUJeBIdPHeXGfAFfVELfWJfXIgAHkUTkVSgDRgFMgGLAhEjVDaLSaMBaNSgUJcKRhQQgXIaURgMQkFHfTgSEmPEdXSiIQmQBPhE
jVDmRSjKRbJCbRTaNScPRgUJgKJhQQlFIgMQmSHPfQgHFmTFcQSgPQmUCPcQiJCcJScKRiHIgXIbPSaURmVQgNHPhBhCGmWGhESh
FQmXDPhEjVDaLSaMBcJScKRhAIaURkFHPcSJcTIcVHhJGhKFhMEcWDcXDhNQdACcAChOQnAPcBBcCBnBcPRgKJcSJhAPdTIcTIgN
PcUHcVHeCFhKFnCFeLThSRhMEnDEhTEhUQnEPcWDcXDhNQnFPdACcACLeElFIkIInGRnHOnIOgLPdOJcSJcTIhXGhJGnJGeCTeDR
hKFnCFnKOeJFhUQnEPcWDcXDhOQnAPcBBcCBLeLfNEgREdFTcPRgKJcKRgXIfTgSEmPEdXSiIQmQBPcJiHIcMSgMHfOSgUQgKJmS
HPfQgHFmTFcQSgPQmUCPeLnLEnMTlKBkIOaGMaVMgXIgNHPiCQgLPaAOdOJcSJmNObVIhKFhMEnDEhNQdACcAChOQnAPcBBcCBLb
FeFBaMBbPSaURiMHkFHcFTiNSiXRiPDnNDnABiCQgLPdOJcSJhQQhAPdTIcTIcVHiQQnOPfAFiRQnPPfVEcXDLcNeIHnBRnQRnLO
eCFeLEbWOcVHhXTjARhJGnJGnROjBGhKFnCFhMEnDEhNQnFPdACcAChOQnAPcBBcCBLeLfTEiDEnMTdXSlKBaGMaSIaVMaWKgXIk
FHfTgSEmPEdXSiIQmQBPbSiMHdJTnSQcQiJCeUSnBReCFbMTJlCTnTJgKJgMQnUHmSHPfQgHFmTFcQSgPQmUCPbAlKBaFNaGMbEN
aVMiHIgXImVQgNHPhBhCGmWGhEShFQmXDPeLfTEiDEnMTdXSlKBaGMaVMhAIkFHPbXHhJGhKFnCFhMEnDEcWDcXDhNQnFPdACcAC
hOQnAPcBBcCBLhBiAGhESjVRhXGcFDiPDnNDbJTjLCnVCjMQnWPeXGiRQnPPfVEcACLfQeVFcQSiJReCFbJCjLCnVCbFTjSBnXBj
MQnWPeXGiQQnOPfAFcCBLhEhUDhBShJQnJGmFDdEdXBaNSgLJdHTgXIoATfQSnCFPaNgUJbPSmVQgNHfTSnDEPbJiJCbMTgKJcKR
gXIbOTaURkFHPbFkEBbITiMHeIOiCQoBJgMQkFHPfQeVFhHFhRSgREaNScPRgLJcKRgXIPbFeFBaMBcJScKRhAIbITbPSaURgNHP
jLCnVCjSBnXBbTOcSJcTIbWOcVHeXGiQQnOPfAFiRQnPPfVELkGiHIlEIbOTiMQkFHoCTnJGcQhNCfQShKQnCFmACPfOiCJoBJcJ
SiHIcMSiMQkFHPbJoDCbFTkEBkIOgXIPjLCnVCnABcTIgMQgNPeIObWOcUHcVHeXGiQQnOPfAFLhEhUDhBShJQnJGmFDcQoECkEO
kPBmKKaNSgLJfQSnCFmACPdXhOBfTShMQnDEkDBPdEdXBkSTfTSkTEaQMoFMgKJkFHPaNgUJlMShQImVQfTfNEdXSjPReLEbFBbO
THmOTmLSoGHiCQoBJlFIkFHPfTkTEhESaQMaGMaSIaWKcFDbRTaNSgLJgXInUHmSHPdFaBJiFTdVIfQSkAFkSTfTSkMNkTEaQMkR
NaVMbMTlJSgKJhAIgNHPiPDnNDjSBnXBbTObUJdPHeXGiQQnOPfAFiRQnPPfVEeKBLgBTkVSoHRkWQoIPgGLAdXjPBmRSjKRbJCb
ITcLScMScNRcORhEjVDaLSaMBaNSkXJhPRaPJaRNaSIfKTbOTaURaINaWKHcPjVRoJDaXRbABdJJeHNaCJbCMaSIbSTbENaKMaWK
HcQiJCaLSjRRbFBbITbPSaURHcQoKCaNSoLJoMPaGMkXJkGIaSIfKTbOTbPSgNPaVMaWKHiJiKCcPRnTJoNQaFNdJJlBIaSIbSTa
URgMQbENaWKHbUJbVIbXHcWDcXDdACcACcBBcCBiImQBoOQoPPmCOkPKbFBbITiJlPCjRRoQBdQNkXJfKTbOTaURaHNaINHlPlRC
oRNlNBdLMdJJbSTfGNaJMaKMHcQlRCaLSlNBdLMdJJbSTbPSaJMaKMHbUJhQQhAPdTIcTIgMQgNPcUHcVHhUQnEPoSOcWDcXDhNQ
nFPmBOoEOdACcAClWOfEBLdXjPBkLSnGRoTGeUSnBRoUFbNSbHRgKPaAJoVGoWFhEjVDlISiGRaSIoXSpARdNKpBKlJShPRpCJnH
GOiKoKCeONdMMoJpDDaBNaQMJpENpFMdQNdLMpBKaAJnIGOhEjVDlISiGRaSIoXSpARdNKpBKlJShPRpCJnIGObUJhAPdTIcTIgN
PeIObWOcUHcVHpGGpHGcWDcXDdACcACcBBcCBLoQlNBkRNoFMaWHaENdBNdCMdDMaSKpIoAFpJFkSEpKEpLTiBTpDDeWMgUQgJFn
LEbJCdJJdGTdHTiHQhQQkIOaGMIpIfPFgIFpMEgTEpNToJDpONgKPnLEbJCkXJkGTgXPhAPkIOaFNIbAlKBeONdMMdNJaFNaGMaS
KIhEjVDaLSjRRbFBcITcJScKRIiCQgLPaAObTOdOJcSJmNObVIdPHeJFfBEcWDcXDlSCcBBcCBLoQlNBkRNoFMaWHaENdBNdCMdD
MaSKpIoAFpJFkSEpKEpLTiBTjVDjKRgUQgJFnLEbJCdJJdGTdHTcKRiHQhQQkIOIpIfPFgIFpMEgTEpNThEDmRSgKPgJFnLEbJCk
XJkGTcJSgXPhAPkIOIbAlKBeONdMMdNJaFNaGMaSKIhEjVDaLSjRRbFBcITcJScKRIiCQgLPaAObTOdOJcSJmNOcTIdPHhLFfBEc
WDcXDcACcBBcCBLkMkTEaENdCMlDIlEIiMQgMQkFPgNPaHNaINaJMaKMgKlEPdFJdGTlDIaSIfKTiMQgMQgNPaWKHdJgUJlDQlEI
aSIbSTgMQkFPgNPaWKHkMkTEdQNdLMpPJpQJmVQmSPbENaVMHlMgWIlJShPRbRJdGTaSIbITbPSaURaWKHiCQgLPdOJcSJhQQhAP
dTIcTIbXHfVELdXjPBmRSjKRbJCbITcLScMScNRcORoCpRGdETdXSlKBoXSpBKeNMhXGcFDfKTbOTcMSaVMHeRpSGfHTjPRbABpA
RpBKpTNhXGcFDbSTcORbENHcQiJCaLSjRRbFBbITbPSaURHbAlKBpTNeNMcFDfKTbENaVMHbXHjBGjCDdACcACcBBcCBLdXjPBmR
SjKRbJCbITcLScMScNRcORpBoXKpUGoWOhESeCFfQFmJFpNDpVTbQTcQSiJCiORcFDfKTaTSaURHpBpAKiAGjVRiJReRGiBDpWTc
QCpXScFDbSTbPSbDRHcQiJCaLSjRRbFBbITbPSaURHcQiJCpXSiORcFDfKTbPSaURHbWObXHpGGpHGcWDcXDdACcACcBBcCBLqAq
BChOQnAPqCCqDEeFBaMBqEKmRSjKReCFpKEgTEbJCbFBbITcMScORiMQkFPaEkMNdGIkSTfNEgREjARhXGfKTbOTaURaHNaINHdC
kTMkGIjNTfSTfTEiDEeSShXGbSTbPSaJMaKMHbVIgMQgNPcUHcVHjMQnWPeXGeJFfVElSCLhBiAGfLSeDRhXGeCFbRTbNSfOSbHR
iERdEdUBmKSoATfQSkAFeMMkPKeLEbFBdFTcRSaQMJfHbGBqFRjGTfPTeVRlUFqGNkPKeLEbFBdJTaORaBNJfQeVFeSSjARhXGeC
FbRTaNScPRJlUkAFqGNeMMeLEdFTaBNaQMJbUJeXGfAFfBEfEBLfQeVFhRShSReCFeLEbITcLScMScNRcORfNkMEcPRoLJaBNoMP
kXJaPJkGIaRNaSIfKTbOTaURgNPfGNaWKHfTkTEaNSnTJaQMoNQdJJaCJlBIbCMaSIbSTbPSgMQjFMaWKHfTfNEfLSeDReCFeLEb
ITbPSaURHfNkMEcPRoLJdQNoMPkXJkGIaSIfKTbOTaURgNPbENaWKHfTkTEaNSnTJdLMoNQdJJlBIaSIbSTbPSgMQaVMaWKHbUJb
VIbXHfAFfVELdCkTMkGIkSEaGkOMcIIkGIoCGTaFlONdHIqHGTbHiCJlDQiARfNRbMJdHIoCGkSETaEkMNdGIfSETiEgLJcKRlEP
bRJcIIkGITlXGhSReLEbITbDRiMQkFPaHNaINaJMaKMfQeVFhRShSReCFeLEbITcLScMScNRcORHaEkMNdGIkSTfNEgREjARhXGf
KTbOTaURaHNaINHdCkTMkGIjNTfSTfTEiDEeSShXGbSTbPSaJMaKMHbVIgMQgNPcUHcVHeXGfAFfVELhBiAGfLSeDRhXGeCFbRTb
NSfOSbHRiERkEkPBmKKfTSoEOfSEbQCcQCoATfQSeVFhHFhSReLEdFTcRScPRJjPkPBqFKfNReVRkSEjGTfPTfQFmJFhRSeLEbFB
dJTaNSaORJfQeVFeSSjARhXGeCFbRTaNScPRJfQeVFhHFhRShSReLEdFTaNScPRJbTObUJeXGfAFfVEeKBLfWJfXIgAHgBTkVSoH
RqIQqJPqKOqLNqMMgGLAbFhOBgUQoLJbITiMQgMQkFPgNPdEdUBjPBdJTfOSbHRgUJiCQoBJgWRhAPaSIfKTcLScMScORiMQgMQn
UPaWKHqNjLCbMTgUQoLJfKTbOTiMQgMQkFPgNPHbGhOBiERgUQnSJoLJhQQaSIcNRcORqOQkFPgNPaWKHiBhUDbRTnTJgUQoLJbS
TiMQgMQkFPgNPHbHgUJcKRqPIiHQqQIaURmVQmSPHaAJkIIeIHmHDoDCkEBeLnDEnFPbIToGHqRHqSEbJCbRTgUQiCQgKPgLPhXh
BGiAGfPTfLSeVFbMTfOSaORJcIdVIdWIbOTbPSaURoGHqRHdFTbMTbNSbHRgUQiCQgKPgLPJnDnAPeLEqSEbFBdJTgKPJeLnDEnE
PcITqPIqQIqSEcFDbRTnSQoBPJaAJqTIqUHqVGoVGqWFoWFqXEmHDoDCkEBOhXhBGrAGhRSfNEbRTbNSfOSbHRfPeVFfRTfTEdFT
bMTbNSaORJeLfTEfNEdFTbNSbHRJeTfQFfSTfNEdJTcRSbHRJeCfQFmJFhRSfNEbRTaNScPRJaAJoVGqWFoWFrBErCEOdUhOBiCQ
oBJdVSiHQqQIcLScMSqOQmSPaNgUJdVSiHQgXIhAPaSIcLSiMQmSPaWKHfPhHFrDFkGTdWRcKIqPIbSTcNRcORmVQnUPHdUjSBcJ
SqPIiHQqQIcMSmVQmSPHcPoLJdWRiHIhQQaSIcNRmVQkFPgNPaWKHaNgUJiHQqQIbPSmVQmSPHpCJrEJkIIbWHrFFrGBkEBOdUhO
BiCQoBJdVSiHQqQIcLScMSqOQmSPaNgUJdVSiHQgXIhAPaSIcLSiMQmSPaWKHfPeVFkGTdWRcKIqPIbSTcNRcORmVQHdUjSBcJSq
PIiHQqQIcMSmVQmSPHaNgUJiHQqQIbPSmVQmSPHpCJrEJkIIbWHqWFoWFrGBkEBObFjPBcPRoLJbITcNRkFPgNPqNcECdETdXBaN
SnTJbOTcLSbDRiMQgMQHbJrHCrICbMTaNScPRnTJoLJbOTcLScNRiMQgMQkFPgNPHbQrICbFTjPBcPRoLJbSTcNRkFPgNPHbFeFB
aMBcJScKRqPIqQIbITbPSaURmVQmSPHpCJrEJqTIeIHoEClWBOrJlFIiMQgMQkFPgNPbNaBJdVSdBNdDIaSIcLSfGNaVMaWKHbHo
BJdWRgXPdBIaSIcNRkFPbENaWKHnSoBJmVQmSPHeHNrKMbTJmNIeIHOnSoBJiHQhQQgXPhAPdEdXBdFTbNSnSJdGTdHTdVSlMSiH
QhQQIbFjPBdJTbHRoBJdWRgWRgXPhAPIoGkFHgNPaWHrJQlFPaSKIbTJkIImMHqUHlWBOmRcECfOSoBJcLScMSbDRmSPdXbGBbNS
bHJiERnSJlMScKIcMScNRcORmVQHbJcDCcECbITaTSbDRHcFcGDcHDcITkNIeEIbPSaURHaAJmNIbWHrLDoECmCBObFjPBcPRnTJ
oLJbITcNRiMQgMQkFPgNPjPlVBbHRgUJiCQoBJgWRhAPaSIcORiMQgMQnUPaWKHbJrHCrICbMTaNScPRnTJoLJbOTcLScNRiMQgM
QkFPgNPHdXbGBbNSiERnSJoLJlMShQQaSIcMScNRcORqOQkFPgNPaWKHbQrICbRTcPRnTJoLJbSTcNRiMQgMQkFPgNPHbHgUJcKR
qPIiHQqQIaURmVQmSPHaAJkIIeIHoEClWBOhRkTEaLSaXBbNSbHRdLMcSJhTEeSkOGfLSkAFaLSaXBbNSbHRdLMcSJjBGeJFLrIb
GRbJCrHCaLSdIBaXBbRTbNSbHRcSJLcGcHDiXDcQSiJRbJCdGTaSIdNKfOSiEReAJLbCMoFMaAJmNIbWHrLDoEClWBOrMJrNIrOH
gBTgCSgDRkWQoIPrPOAoQlNBrQBrRFrSFqGNfVLpONeWMeCFfQFfTEbJCdIBbITaTSaHNaINaJMaKMbXLdPLrTcCLkPKmXPcXLmU
PoDCkEBlKBgKPaAOdCMcFDcGDlHJcJIfKTcLScMSmSPqUOaVMcVLHaBdBNbNJaPJdVScJIaRNaSIcLScMSfGNaWKHgUlDQbNJkNI
dVSaSIbPSqOQaWKHrTcALkPKmXPcXLlRCmQPkEBeKBdLMbULgXPkIOcFDcGDaNJkNIbSTbPSkFPgNPeIObWOaJMaKMbXLdPLHrUr
GBrVBpJFgIFiRQnPPhNQoEOfQFeLEcDCbFBdIBbITaTSmVQmSPqUOHbHJdWIcNHeVFhHFfNEgREcHDiXDcECbLCaXBbGBiKoKCrW
CrXGpGGsANfALpTNeNMhXGhBGfQFcFDcDCbRTcRSdQNeONdLMdMMbULeALdDoFMdGIbSTjXHdFTbNSfOSaQMJlDqTIiMQbWOkNIb
SHdJTaNSpPQbTOJaFaINkNIbSHdJTaNSeONJqAmICsBCsCGsDGiQQnOPhUQrLOhBGeCFcGDbJCcDCbRTcRSnSQoBPrEOJbHJdKIc
KIbDHaUHiAGlXGeVFhHFcHDiXDcECbLCRlNsEBrXGpGGfVLeNMaHNaWHhBGsFGfTElLDdIBoQBgUQdQNdNJsGSiHQhQQaENdBNdC
MdDMbVLeBLaSKdXaTSbPHaWHfHBbRTdJJdNJdGTdHTdVSlMSaSKIfHdXBbNSfKTbPHdJJdGTdHTdVSlMSIsHcSLfKHdJTlHJkGTc
JSeBLIrGsIBsCGsDGnPPrLOiMQaWHlOGeLEsJDbFBrUBlVBgUQdQNdNJcITrJQlFPqTOaFNaSKIaOJcPJdWIcOHiAGlXGfNEgREc
HDaXBbGBRoQeKBrQBrRFsKFqGNeMMpONsLLeCFfQFeLEcDCbFBbITaTSaHNaINaJMaKMbXLdPLaBdBNlHJkGIfKTbOTcLScMSfGN
HnToNQdJJkNIbSTbPSgMQHrUsMBrVBpJFgJFiRQsNOhNQnFPeCFfTEbJCbFBdIBbITaTSmVQmSPqUOHaBdBNlHJkGIfKTbOTcLSc
MSbENHaOJcPJdKIcKIcNHeDFhSEiJCjPBRoQlNBrQBrRFrSFqGNfVLpONeWMeCFfQFfTEbJCdIBbITaTSaHNaINaJMaKMbXLdPLa
BdBNdFJdGTcJIfKTcLScMSfGNHnToNQaNJlBIbSTbPSgMQHrUrGBrVBpJFgIFiRQnPPhNQoEOfQFeLEcDCbFBdIBbITaTSmVQmSP
qUOHaBdBNdFJdGTcJIfKTcLScMSbENHiEJgWIcNHeVFhHFfNEgREcECbLCaXBbGBReKsEBrXGsOGeMMsPLaHNaWHhXGsFGeLElLD
bFBoQBgUQdQNdNJcITiHQhQQaENdBNdCMdDMbVLeBLaSKdEdUBdFTcRSaNJdNJdGTdHTdVSlMSaSKIbWaAObTObSHaNJdGTdHTdV
SlMSaDOIbWbTObSHaNJdGTdHTdVSlMSqTOIiTdUBaNSbSTjXHkXJkGTcJSIsMsIBsCGnIGsNOnEPiMQaWHlOGfTEsJDdIBrUBlVB
gUQdQNdNJsGSrJQlFPqTOaFNaSKIiEJdWIbDHaUHjAGhSEjVDjPBRiKfDCrWCrXGsOGsANhIMpTNsPLhXGhBGeCFcGDbJCbRTcRS
dQNeONdLMdMMbULeALdBbENcJIsQHdFTbMTbNSfOSbBNJoMgNPkGIaSIfKTbPHdJTaNSgKPgLPdNKJaFaINdGIfKTbPHdJTaNSeO
NJqAqBCsBCsCGnIGiQQnKOhUQnEPhXGfQFcFDbJCcDCbRTcRSnSQoBPrEOJdBbENcJIsQHdFTbMTbNSfOSaBNJbHJgWIcOHjAGeD
FjVDiJCRoQeKBrQBrRFsKFqGNeMMpONsLLeCFfQFeLEcDCbFBbITaTSaHNaINaJMaKMbXLdPLsRmBOkPKoSOjWMmACrGBkEBePMs
SBgKPaAObVLcFDcGDlHJcJIfKTcLScMSmSPqUOaVMcVLHaBdBNbNJaPJdVScJIaRNaSIcLScMSfGNaWKHgUlDQbNJkNIdVSaSIbP
SqOQaWKHsRmCOkPKoSOjWMjIMsTCkDBeKBbULgXPkIOcFDcGDaNJkNIbSTbPSkFPgNPeIObWOaKMbXLdPLHrUsMBrVBpJFgJFiRQ
sNOhNQnFPeCFfTEbJCbFBdIBbITaTSmVQmSPqUOHbHJdWIcNHeDFhSEjVDiJCjPBRfWJfXIgAHrMJrNIrOHgBTgCSgDRqJPqKOqM
MsULAbAkPBkQKaFNbENeLTfTEiDEaNSgUJiFTiHImOTbPSiMHgSErUBcPjVRdJJeCTfQFmJFhEDaNSgUJgHFfSThRSfNEdUSaXRi
IBQpBpAKpSRpUGeDRgJFsVRhSRnLEaAOhPRgUJhCGgHFgSEQbMaOJcPJkGTcKIiHIbOTaURgMHiJRgPCQbAkPBkQKaFNbENpWTcQ
CiFTcJSiHIbOTbPSgMHrUBQeFaXBbGBcKRhQIbPSiMHiNSjVRhFDQbAkPBkQKaFNbENpWTcQCbRTiCJdHTcJShQIbPSiMHrUBQbT
OcSJbVIbWObXHhJGpGGhKFhMEcWDcXDhNQdACcAChOQcBBcCBlRaQMaJMbQCdJJsQHeCTfQFmJFgHFaNSgUJcSJhQQdTIcTIgMQc
UHcVHhKFfSThRShMEhTEhUQcWDcXDhNQdACcACLpBoXKpRSpUGjOShRSnLEaAOhCGaNSgUJcSJhQQdTIcTIgMQeIObWOcUHcVHhJ
GpGGhMEhNQdACcAChOQcBBcCBLbAkPBkQKaFNbENeLTfTEiDEgSErUBiFTcJSiHIgMHeCTgHQgUgKJiHQgXPkIIgIPgJOFfSfNEd
JTiERgUJiGRiHIdJgUJfSTfNEjPRiIBQeRiAGdJTiERgUJQbAkPBkQKaFNeLTfTEiDEiFTcJSiHIgSErUBQsWNbQCeCThVRFcOjP
RbABaFNbIHeLTfTEiDEgSEpONoKCcJSiHIgMHjGTeVRgHQsKMFaGpDMeWMkGIeLTfTEiDEgSEhEDbKSgPCcJSiHIgHQFiCQgLPaA
ObTOdOJcSJbVIhJGfPTfLSeDRhKFeJFhMEhUQcWDcXDlSChOQcBBcCBLeCfQFmJFfSTiDEdJTaNSgUJcJSiHIgHFeCgJFrCOdJTg
UJgHFfSTfNEgREsXEjPRiIBQeCgJFfSTnLEkIOaSIaWKdJTgUJqOHmVHgHFQbAkPBkQKaFNeLTfTEiDEpONiFTcJSiHIfLSeVFgS
EpWTiJRgPCrUBQkGcKIfPTgJFeLTnLEjVRoJDaXRbABkIOaFNbENiHIgMHgSEQiCQaAObTOdOJcSJmNObVIdPHhKFhMEcWDcXDhN
QdACcAChOQcBBcCBLaUeDRfNRbSHeCFeLEkSEbQTcQCmOTbPSiMHiWTiNSiPDhNCiCQdOJcSJhQQdTIcTIcVHiQQfAFiRQfVEcXD
LcQiJCoXSpARbPSiLRiMHpSRhCQpBKgXaGImSPtAHaJMlNMkPBmKKfOSoBJaAJlMSlFIkIIkFPeIHcKgXIeVRrDPgSiIQeLEdETd
UBtBSdDImQPjEMiTBeCTgIPFaUaKHhHRsKMFaUgNHhHRnCPFmLStAHlNMkPBgSiIQeLEdETdUBfOSoBJoPPmKSKaAJlBIaDIqTIr
FFfSTnLEOgKgXPcPJpCJrEJcKIaDIqTIcNRkFPeIHOgSgTEiIQsMPjEBbQcECbMTcPRgKJkFPgNPaVHMlNMkPBgSgTEiIQmQBeLn
DEpVTmUCPoPPkQTKpCJrEJnLEOrJlFImNIiMQkFPeIHOjVRpDMdXjPBlMSgWRlFIkIIkFPeIHdEdUBtBSbOTgNHeCTrDPiEoBJkF
PaVHiJRjEMbQCiTBeCTFaUaKHhHRsKMFaUgNHhHRnCPFdDImLStAHlNMkPBcQiJCfOSiERoBJoPPKaAJlBIqTIrFFfSTnLEObAlK
BaHNaJMeIHOdUiIBtBSnCFgSQqSPtBmUPdUSlACdEBhHFeLThSRgTPEhVnCFfNRnDPEmQtBPdUSiIBnCFgSQnDPEdDImLSiLRtAH
lNMkPBqNbLCnMTdETbGRmQBeLnDEpVTmUCPoPPkQTqFRKlBIqTIgJFfSTnLEOiXRjWMDiNSfJNeNMiBDhXTmWPsDPnIOGcQlRCdX
SlKBeNMtCMtDNtEFtFNqDEiBDoXShXThDMpBKGrFeIOjHFgHFpEOoXSeHNaCJaRNdSIbPSiMHhCQoVOsOMpBKGtGNsANqGNeMMeA
JeBIbWObXHpRSeSSjARhJGnROjBGhKFrSFhLFhMEfBEjCDhNQdACcAChOQmCOcBBcCBLbSaUHfPTeVFeLTfNEgREiJRiKCaXRbAB
aFNaSIbENaWKiHIiMHgSEtEtBFdNKlISdWIjVRmXPbKScERdFJlBIhXTrAGlXGeCTfLSeVFhHFtHDbQCmOTcORaVHrKMgNPmQPjE
MlNMgUJrJImVHhCGgHFhRSfNEfHTdUSjPRiIBQhXiAGlXGiBTjVRhXhBGrAGiBThESDtEtBFdUSmQPdNKeEIdBIaTSbDRaHHdEBt
INoQNkPBkQKbMThPRgKJmWPsDPbOTkFPbEHaVHlXGsKFpNTiNSjVRfINpDMDtBdDItEFbKSmQPaQMdNKdGIbQCdEBbRTgKJmWPsD
PbOTcMSkFPbEHaVHhXTiAGlXGsKFiNSjVRoJNpDMDtBdDIcMStEFbKSmQPaQMdNKdGIbSHeLTiDEgREbQCiTBbMTlJShPRgKJmWP
sDPkFPaVHhXTeSSiAGlXGsKFjVRpDMDeHNrKMgNPgUJrJImVHhCGgSErUBQdEaXBbOTaURgMHpWTiJRgPCQiJiKCaXRbABaFNaSI
dNKbENpPJnSJiHIaURgMHQtCrKMoFMtGNpBKtDNtFNpDMiCJiMHiAGtJGgHFgSEjVRhFDQbSaUHfPTeVFeLTfNEgREiJRiKCaXRb
ABaFNbENhQIiMHgSEQsANqGNeAJeBIbXHhJGhKFrSFhLFhMEoSOcWDcXDhNQmBOoEOdACcAChOQnAPmCOlWOcBBcCBLbDbGRkEBk
IObOHiBThEDiFTcJSiHIhUDpWTiJRhNQnSoBJbTJiHQgXPkIImAPmIOClOpBGtKKaFNsANiBThEDiFTcJSiHIsCGhKFhUDbQThNQ
CaGkTMkGIhIMfTEiBThEDcJSiHIfLShKFhUDhNQCbFjPBbSTcORiMHkEkPBtLKkIObCMiHIQePMnABfJNtMDbQTbLRmAPjIMtNKC
sWNeGNiPDqNTbKSjLChOBbVIgMQgNPeIObWOcUHcVHjMQeXGeJFiRQfVElSCeKBLoDaAObKCmKSaNSgUJhNChOQkPKkAdLMoAFbQ
TrICbHRaAJmBClUkAFdQNdLMaAJOiXnEDkBRiJRnFPeVhKFiJRhNQCaBlONfOJpRGtOSdDInJPjHSfLSkAMoCGeCFoAFbQTmAPCl
BIqTImHDqNTmBCOiXnEDkBRiJRnFPjICkFaVHsDPkOGMaUeDRkFHeCFbQTnFCgKPgLPaQJMpBGhJnJGhUQmFDhKnCFhNQmACPtPP
KmMHqUHmHDoDCOfNRtQMkAdLMoAFbQTrICbHRaAJmBClUkAFdQNdLMaAJOiXnEDkBRiJRnFPeVhKFiJRhNQCmSgKPaQJcOHeVRkA
MeCFoAFbQTCeIHmHDmBCOiAhJGjVRhUQnFtOCpRSeSShJGhUQmEPDtOnJPnFCpRSeSShJGhUQnEPDtOpRSeSSnCPrIChXGoCGoAF
iBTiXRmFPDlJSaCJdDItRMpBGhJnJGhUQmFDhKnCFhNQmACPtPPKlBIqTImHDqNToDCOsVRjDMEjOShRShSRqGNeMMeLEkSEdETk
DPrGOBhBkOGfQSkAFeMMtLMmKSeLEfJNtMDsWNtSCdETePMkPKBeGNiPDjLCdUSjRRjSBbUJeBIdPHjMQoVOeXGiQQoWOfAFhTEf
DClWOfEBLaUkFHfNRkDPkEBgLPgNPeIOfTEiDEnSJbPSiMHeSSjARhJGhOBiJoECkEOkPBqFKcPRiCJeVRhKFtTCQdJcPJgUJdHT
hQIbITaURgMHfNRhMEQlOpBGtKKaBNbENiBThEDlCTgUJcJSiHImOTbPSiMHsCGhUDQkPqFKiXRmHDbGRkEBeIOiLRiMHhUDhOBQ
eVhSRfQFmJFiDEaNScPRiCJcJSiHIQkTaQMaVMfTEdJJaNSgUJdHThQIbITbPSgMHQbTObUJcTIbWObXHeXGiQQfAFiRQfVEeKBL
kPmKKiNSmGDmHDdUSkEBeIObPSiMHiPDhOBiCQdOJcSJhQQkIOmNOdTIcTIcVHiQQfAFiRQfVEeKBLkEkPBqFKgWRkIOdCIaJMaK
MkOMbDRiMHiARhJGlOpBGtKKaFNsANiBThEDbKSiJCiFTcJSiHIsCGjGTeVRhKFhUDQbQcQCkJTeFBcJSiHIbSTbPSiMHhNCQbQo
DCbFTkEBkIOaSIdNKpPJnSJbSTiMHhNCQkGcKIeDRlUFfNRkMEiBTmHDbFTkEBaBNkIOaFNiCJiHIhUDQjLChOBeAJbVIgMQeIOb
WOcUHcVHeXGiQQfAFfVEeKBLtStOCdDIaVMaWKjHSjOShRSkDPlBIfKHeCFjJFeLEkSEbQTiJCdETaMBiERgLPaQJoFMnJPkOMiW
TjVDrJIiMHpRSeSSiARhJGhNChOBiJoECkEOkPBqFKcPRiCJeVRhKFtTCQdJaQJoFMkTMiBThEDkJTdUSjPBaNSgUJgMHfNRhMEh
UDQiBjVDbFTjPBdJTcPJeVRlUFfNRkMEaBNkRNhPRgUJiMHhUDhOBQhBkOGhESpDMhBiAGlXGhESjVRDaWtSKtOCkNIaTSqUHlJS
gKPaAOdLJdDIaVMpRSeSSkOMnFCqRHtUHhXGoCGiBTmFPmGODaWtSKtOCkNImLSmSHlJSgKPdLJdDIaVMpRSeSSkOMnFCqRHhXGo
CGiBTmFPDgLPnSJrJIiMHhUDQeVlUFhSRkMEaBNaFNaSIaWKcPRiCJiHIqOHmVHQdEjPBdJTcPJdHTdWIeVRlUFfNRkMEaBNbENh
PRgUJhQIgMHhOBQiPDjLCjSBbTObUJeBIdPHoVOeXGiQQfAFiRQrCOfVEfDCeKBLkUTkVSoHRkWQqJPqKOqLNqMMgGLAdXjPBbNS
bHRaAJdXjPBlISiGRaDIOcLScMScNRcORdFaNJhESjVDpVTbQTiJCaLSaMBhPRaPJaRNaSIfKTbOTaURaINaWKHsFpBGrUQkPBpA
KmKKiAGjVRoJDdUSbABeHNaCJlISiGRbCMaSIbPScORqOQbENaKMaWKHcQiJCdVSdWRkIIcQiJClJShPRpCJObPSaURmMOHgKbBJ
aBJlEPdBNgUgVJaQJlDQdDMIbAlKBaFNaGMIaSIqOQnUPbENaVMaWKHgKbBJaBJlEPdBNiCaQJlDQdDMIiCoBJlDQhAPIbAlKBaF
NaGMIaSIiMQgMQnUPbENaVMaWKHgLaBJlEPdBNgUgVJaQJlDQdDMInSgLJhQQlEPIbAlKBaFNaGMIaSIqOQkFPgNPbENaVMaWKHb
RbBJaBJdGTdBNbMgVJaQJkGTdDMIbAlKBaFNaGMIaSIbITbENaVMaWKHbTObUJbVIbWObXHpGGpHGcWDcXDdACcACcBBcCBdLdNJ
lNMkPBaFaGIaSIoQNlNMkPBKgKdNJsDPpBGgIPqEFKtKkQTbRTdNJKlDlEIaSIsCQsDPpBGKbGmQBoPPqFRiGRaSImCOtVBKbITb
DRiMQkFPaHNaINaJMaKMdLdNJlNMkPBhXiAGlXGpBGiBTcHDjPRkPBKaFaGIaSIoQNlNMkPBKgKdNJsDPpBGgIPqEFKtKkQTbRTd
NJKlDlEIaSIsCQsDPpBGKhEjVDlISiGRaSIKbITcLScMScNRcORiMQkFPaHNaINaJMaKMHbNdNJsGSaSKbMdNJcITaSKIbQiJCdF
TbMTaNJtWJlMScKRtXKIfOdNJcJSaSKIlDIiCQoBJfKTbOTaTSaURiMQnUPuAKHbJcDCbKCdETiUSdXSkPBeTfQFqEFfSTjOSuBE
KdEmQBtKToPPmCOtVBKlDlEIaSIsCQsDPpBGKfKTbOTaTSiMQkFPHdFaBJpVTbQTlGNiKNoKClHJlISdCMaSIfKTbOTcMSaHNaVM
aWKHbHdNJdKRaSKbRdNJdHTaSKIpBpAKiJRpUGcQCaAOtWJcJSgWRtXKIlEIgLPnSJbSTbPSbDRqOQkFPuAKHbQcECbFTkCRkPBf
PeVFqEFeLTsVRuBEKlPlRCdQNdLMdNJKlDlEIaSIsCQsDPpBGKbGmQBoPPqFRiGRaSImCOtVBKbSTbDRiMQkFPaHNaINaJMaKMHp
UpBGpAKaAOjVRlLDuCJnSJiGRaENaSIcORqOQbENaWKHkDBbUJhQQhAPdTIcTIgMQgNPcUHcVHpGGpHGrSFhLFsNOhTEnEPoSOcW
DcXDnFPmBOoEOdACcAClWOfEBLdXjPBkLSnGRoTGeUSnBRoUFbNSbHRgKPaAJoVGoWFhEjVDlISiGRaSIoXSpARdNKpBKlJShPRp
CJnHGOlEdSInUPtAHlNMiTBtKTdLMpBKbRTgKPaAJnIGOhEjVDlISiGRaSIoXSpARdNKpBKlJShPRpCJnIGObUJhAPdTIcTIgNPe
IObWOcUHcVHpGGpHGcWDcXDcBBcCBLoQlNBkRNoFMaWHaENdBNdCMdDMaSKeTjHFpLTiBThESjVDoXSpARpBKpUGdGTsGScKRkIO
IrUrVBgUQjHFbABfOSaOJfLShVFjVRpONhEDrICoXSpARpBKpUGcJSdKRlDQkIOaFNIbAlKBeONdMMdNJaFNaGMaSKIhEjVDoXSp
ARpBKpUGcJScKRkIOIiCQdOJcSJbVIdPHpGGpHGnKOeJFcWDcXDlSCcBBcCBLoQlNBkRNoFMaWHaENdBNdCMdDMaSKdUhESjVDdE
BtKTpARpBKpUGdGTdHTsGScKRkIOIcQiJCbPScOHjVRhEDoXSpARpBKoGHpUGcJSdKRlDQkIOIbAlKBeONdMMdNJaFNaGMaSKIhE
jVDoXSpARpBKpUGcJScKRkIOIiCQaAOdOJcSJmNOcTIdPHpGGpHGcWDcXDdACcACcBBcCBLkMkTEaENdCMlDIlEIiMQgMQkFPgNP
aHNaINaJMaKMbQqCCdFTgKJlEPkSEpKEqDEqACmICoDCbMTaNJlMSlDIaSIfKTbOTaTSiMQgMQgNPeIOaWKHqFfNRkPKfTEiDEkE
BaNSgUJdKRlDQlEIaSIbPSbDRgMQkFPgNPeIOaWKHkMkTEdQNdLMpPJpQJmVQmSPbENaVMHlMgWIlJShPRbRJdGTaSIbITbPSaUR
aWKHgKlEPcRJlMSlDIaSIbPSiMQgMQgNPaWKHaOgUJgWRlDQlEIaSIaURgMQkFPgNPaWKHiCQgLPdOJcSJhQQhAPdTIcTIbWObXH
iQQfAFfVErLOcXDfDCeKBLbCtXIlNMkPBhXpBGiBTiSDjWDlNMkPBKbHaQJjURjVRiSDjWDlNMkPBKoMtXIgTPuBEKoQlNBaRNbC
MtXIKdHcJIdWIiDSgRRpKEgTEoOQoPPkQTqCEhXTpBGoSOtMDtSCKdXjPBoXSpARKqACqBCbITcLScMScNRcORiMQgMQkFPgNPaH
NaINaJMaKMdEjEBtKTrKMdNJlNMkPBlBlDIrJIaDIhXTsCQnIOlOGpBGoQNkPBKkKpRGpVTbQTcQSiJCoXSpARKsDlOGoPPuDNmW
PpBGKoSOtMDfKTbOTaTSaURiMQgMQnUPeIOfGNaVMaWKHiEnSJjPRrUQtIBpAReHNdNJoQNkPBrUtIBeHNaCJtJQsCQkOGpBGoQN
lNMkPBKhAtBPgWIrJIdBImJFiNSoJDdUSjPRrUQmQPtIBpAReHNaCJeSSkOGsKFoQNlNMkPBKiNoJDdUStIBuDNmKSeHNdNJKsCk
OGoOQsRMtJQpBGKiNoJDdUStIBeHNdMJeNMgQMoKMuEDcQCoXSpARuDNmKSKuFFoSOtMDbPSbDRqOQgNPeIObENjFMaWKHaFaGIt
XItINoQNjEMlNMkPBhXpBGiBTiSDjWDjEMlNMkPBKdWaGIjURjVRiSDjWDjEMlNMkPBKrJlFItXIpJQgIPqEFKtIjEBuDNsRMeHN
rKMdNJoSOtMDKbMaNJbHJmJShHRpJFgIFoOQoPPkQTrVFhXTpBGoSOtMDtVBKcQiJCoXSpARKrUBsMBbOTbPSaURmVQmSPbENaVM
HtIjEBeHNrKMdNJoQNlNMkPBtIjEBfJNeNMiBDhXTpBGoQNlNMkPBKcQiJCoXSpARKbMaNJbHJrASlXRsDGoPPkQThXTmWPpBGKo
SOtMDbOTbPSaURnUPbENaVMaWKHtIjEBeHNrKMdNJoQNlNMkPBiJaXRtIBaFNbQCdHIhXTpBGoQNkPBKcQiJCoXSpARKtIaFNfHB
uDNkQTdHIhXTpBGKoSOtMDbSTbPSaURbENaVMaWKHeAJeBIbWObXHnROjBGrSFhLFuGEfBEjCDhNQnFPdACcAChOQnAPmCOlWOcB
BcCBLbCtXIlNMkPBgKaQJtWJmWPsDPsOGpBGlNMkPBKtCoQNlNMkPBKoMtXIgTPuBEKoQlNBaRNbCMtXIKiImQBoOQoPPsCQsDPp
BGKdXjPBoXSpARKcLScMScNRcORgMQkFPgNPaHNaINaJMaKMuAKrEdNJrFOgJOqEFdEjEBtKTrKMdNJlNMkPBKeCfQFmJFoWFcQS
iJCdGTcKRlDIrJIaDIqTIsCQnHOnIOpBGKpNhEDpVTbQTcQSiJCoXSpARKfKTbOTaTSaURiMQgMQeIOaVMHrEdNJrFOgJOqEFjVo
JDjPRtIBpAReHNdNJoQNkPBKrUtIBeHNaCJlDQlEIlFIaDIqTIsCQsDPnIOpBGoQNlNMkPBKjVoJDjPRtIBpAReHNaCJoQNlNMkP
BKmXoJDmQPePBoPPsRMeHNrKMdNJtVBKoOlDQlEIlFIaDIqTIsCQsDPnIOpBGKoAjHFeVFhHFiBThESjVDiJRcQCoXSpARKbSTbP
SbDRgMQkFPgNPeIObENjFMHaFaGItXItINoQNjEMlNMkPBgXaGIaSImWPsDPsOGpBGjEMlNMkPBKtCiKNoKMtNCKrJlFItXIpJQg
IPqEFKtIjEBuDNsRMeHNrKMdNJKgPmUCoOQoPPsCQsDPpBGKcQiJCoXSpARKrUBsMBbPSaURmVQmSPbENaVMHrEdNJrFOgJOqEFt
IjEBeHNrKMdNJoQNlNMkPBKcQiJCaLSjRRbFBpVTmDCiVDmEDsCQsDPpBGKcQiJCoXSpARKtMDtSCbITbPSaUReIObENaVMaWKHr
EdNJrFOgJOqEFtIjEBeHNrKMdNJoQNlNMkPBKcQiJCaLSaMBcKRlDIaDIqTIsCQnIOpBGKcQiJCoXSpARKbPSaURiMQgMQeIObEN
aVMHrEdNJrFOgJOqEFtIjEBeHNrKMdNJoQNlNMkPBKmDiVDmEDqAClDQlEIlFIaDIqTIsCQsDPnIOpBGKcQiJCoXSpARKtMDqBCt
SCbPSaURgMQkFPgNPeIObENaVMaWKHeAJeBIbWObXHpGGpHGrSFhLFuGEfBEoSOcWDcXDhNQnFPdACcACnAPmCOlWOcBBcCBLgXt
XIuHPuIDuJPkPBkIaSIkEOkPBKdCtXIkTMuBEKtKkQTcITtXIKbKbLCmKSqFRqCClISiGRaSIqDEtSCKpKEgTEbITcMScORiMQkF
PaJMaKMiHtXItTQlRCtNCkHMkPBkIaSIkEOkPBKeRjAGeCThHRqEFKbMcRJdNJcITdVStXIKfTfNEgREmKSqFRlISaSIKfKTbOTa
TSaURiMQjFMHgXtXIuHPuIDuJPkPBkIaSIkEOkPBKeRjAGeCThHRqEFKbMcRJdNJcITdVStXIKfTfNEgREmKSqFRlISaSIKfKTbO
TaTSaURkFPHfTfNEgREmKSqFRkPKkEBlISkIOaSIaTSaURaWKHgXtXImAPlPCtNCoRNkPBkIaSIkEOkPBKdCtXIkTMuBEKlCaOJd
NJdHTdWRtXIKfTfNEgREmKSqFRiGRaSIKgTEbSTbPSbDRkFPfGNaJMaKMHgXtXIuHPuIDuJPkPBkIaSIkEOkPBKdCtXIkTMuBEKl
CaOJdNJdHTdWRtXIKfTfNEgREmKSqFRiGRaSIKgTEbSTbPSbDRkFPaJMaKMHoUFeAJbVIgMQgNPcUHcVHjMQnWPeXGeJFnPPfVEf
CDoEOlSCeKBLmVmSHaWHuKQuHPuIDkDlNBkFPaVHuAHkAMqEFkPBKlUkAFqGNeMMeLEdETkPBKbEaVHaWHkMNkTMuBEKrUsMBkDB
rVBoNQoMPtXItEFtVBKtLuLNtRMpBGKuEiVDmEDmFDjRRuMQtPPuNDrVBtEFrCOqDEtVBKpJFgIFbHRgUQiCQgKPgLPdQNeONdLM
dMMnFkDPoQBuLNpBGbQCbFTtINkPBkDoQBtPPpENtINkPBKoCkOGkQToFMaWHKkKpRGfQSeVFhHFkQTqFRKrCOqDEoDCdFTbMTcR
ScPRpQPaAObBNaQMdNKJhUlVQlNBtRMpBGiBDbFTjEMkPBlVlNBuMQpFMjEMkPBKcOmVHsCQlOGeVRlUFqFRkRNaWHpBGKpRlOGj
OShRSuOEkMEoXSkRNaWHKgNtOPgWIcOHmVHpRSsCQnJPlOGeVRlUFjOShRSuOEkMErHCoKCaLSlKBqFRdBIkRNtAHtRMpBGKbPcO
HgNHpRSnJPlOGeVRqGNfQFmJFgREtPPoXSmKSqFRKaSIrCOqDEmHDoDCdJTaNSaORpPQgLPaAOaBNgVMdNKJuPaWHuQPtNCkDlNB
gXPaGIaSIuRMqEFkPBKlUkAFqGNeMMeLEdETkPBKoFaWHkTMuBEKrUsMBkDBsIBuSQuPPaWHuTGtVBKtLuUNuRMqEFKrIqACqBCm
ACjRRuMQtPPsBCsIBuTGrCOqDEtVBKsCGsDGcPRnSQoBPaBNaQMtWKJlUkAFqGNeMMeLEdETkPBlUkAFkRNoFMaWHKfQeVFhHFmK
SqFRKaNScPRaBNaQMJuVEbUJeBIdPHjMQnWPoVOeXGiQQnOPoWOfAFhTEfCDfDClWOfEBLgXtXIuQPtNCpIpJFgIFtEFqDEuWQuQ
PtNCKdCtXIkTMuBEKtKkQTcITtXIKfQeVFmKSqFRpIFtEFqDEKpKEgTEbITcLScMScNRcORiMQgMQkFPgNPaJMaKMuAKiWhFDdET
iIQhOQeGBuXQtLNePMkPKmHDaMBkEBhPRaPJaRNbCMaSIfKTbOTaURgMQeIOfGNaVMaWKHfTkTEtLMmKSeGNkPKeFBkEBlJSaCJa
RNbCMaSIbPSeIObENjFMaWKHgKdNJuJPkPBpItEFpKEgTEqDEvAQuJPkPBKdLdNJvBMuBEKtKkQTcITtXIKfTfNEmKSqFRpIEtEF
qDEKpJFgIFbITbPSaURmVQmSPaVMuAKHfTfNEgREmKSqFRkPKkEBbPSaUReIOHbTObUJbVIbWObXHiQQnOPfAFiRQnPPfVEfDCeK
BLlVkDBiMQkFPeIHlWBfTfNEgREdXSjPRkDBkFPeIHmCBOpQaCJlEPdSIkOMoCGkQTaJMkPKbITkFPeIHkEBOfTfNEgREmKSqFRl
ISiGRaSIaWKkPKmLSiLRmMHkEBOiCQgLPdOJcSJhQQhAPkIOdTIcTIbWObXHeXGfVEeKBLgXtXIuQPtNCkIaSIkEOkPBKdCtXIkT
MuBEKtKkQTcITtXIKbKbLCmICoDCmKSqFRqCClISiGRkIOaSIqDEKpKEgTEbITcMScORiMQkFPaJMaKMiHtXIuWQtNCkIaSIkEOk
PBKaEtXIkMNuBEKbMcRJdNJcITdVStXIKfTfNEgREmKSqFRlISaSIKpKEfKTbOTaTSaURiMQaHNaINHgXtXIuQPtNCkIaSIkEOkP
BKdCtXIkTMuBEKlCaOJdNJdHTdWRtXIKfTfNEgREmKSqFRiGRaSIKgTEbSTbPSbDRkFPaJMaKMHeAJbVIgMQgNPeIObWOcUHcVHi
QQnOPfAFfVEfDCeKBLmVmSHaWHvAQuJPkPBkDlNBkFPaVHuAHkAMqEFkPBKpItEFpKEgTEqDEvAQuJPkPBKbEaVHaWHvCNvBMuBE
KkMkTEaRNbCMtXIKtLuLNtRMpBGKfTfNEvDSjURiVDsJDmEDmFDuMQtPPmKSqFRpIEuNDtEFqDEKpJFgIFbNSfOSbHRiERgUQiCQ
gKPgLPdQNeONdLMdMMqUaWHkEOkPBbScLHnUHfQSgIPkSTfNEgREpIFcKRlDIaDIqTIcMSmVHeIHpKEgTEvAQuJPkEOkPBKfQkAF
fTSkTEmKSoFMaWHKkKpRGfQSeVFhHFkQTqFRKpJFtEFqDEdFTbMTcRScPRgUQiCQaAOaQMdNKJqUaWHkEOkPBpIpJFlDQlEIlFIa
DIqTIpKEgTEvAQuJPkEOkPBKeVlUFfNRkMEqFRkRNaWHKeVlUFfNRkMEqFRkRNtAHtRMpBGKdHgWIhAIbITcOHgNHnJPvEGeVRkA
MfQFmJFtPPmKSqFRKgIFtEFqDEdJTaNSaORiCQgKPgLPaAOaBNgVMdNKJuPaWHuJPkPBkDlNBgXPaGIaSIuRMqEFkPBKvFuTGpKE
gTEqDEvAQuJPkPBKoFaWHvBMuBEKkMkTEkRNoFMaWHKtLuUNuRMqEFKfTfNEvGSkBRqACtTCqBCmACuMQtPPmKSqFRvFEsBCuTGq
DEKsCGsDGaNScPRnSQoBPaBNaQMtWKJqUaWHkEOkPBfQeVFeSSjARhXGjGTpIFpKEgTEvAQuJPkPBKkMkTEkRNoFMaWHKfQeVFhH
FmKSqFRKtEFqDEbRTaNScPRaAOaBNaQMdNKJqUaWHkEOkPBfQhRSgREpIFcKRlDIaDIqTIpKEgTEvAQuJPkEOkPBKkMkTEkRNoFM
aWHKfQeVFhHFmKSqFRKpJFtEFqDEaNScPRgUQiCQaAOaBNaQMdNKJqUaWHkEOkPBpIpJFlDQlEIlFIaDIqTIpKEgTEvAQuJPkEOk
PBKkMkTEkRNoFMaWHKfQeVFhHFmKSqFRKgIFtEFqDEaNScPRiCQgKPgLPaAOaBNaQMdNKJbTObUJeBIdPHoVOeXGfAFiRQnPPrCO
fVEfCDfDCeKBLfWJfXIgAHkUTkVSoHRqIQqJPqKOqLNqMMgGLAeCfQFeVFfSThRSfNEfKTbOTcLScMSbDReLfTEfPTfLSeVFfNEb
STbPSbDRHfPmJFeLTfTEiDEaNSuCJrEJmNOaSIbSTaTScNRcORmMOaWKHnLaAOcSJeBLeLEdJTcPJoBJeEIhAPaSIbITaURnUPeI
ObWOcULaWKHfPmJFeLTfTEiDEbNSuCJbSTbPScNRcORHnLaAOcSJeBLeLEdFTcPJeEIaSIbSTaUReIObWOcULaWKHgUJiHIiMHgH
FhKFgSEhMEhXhBGiAGfPTfLSeVFdFTbMTbNSfOSaOReCfQFeRTeSSiAGeVFdJTaNSaORJdUjPBmKSfQShHRkPKeCFoAFfSTfNEaX
BdJTcRSbHRJfHbGBkQThVReDRkPKeCTfQFmJFhRSfNEaXBbRTaNScPRJeCfQFmJFfSThRSfNEdJTaNSbHRJgUJhCGhJGgHFhKFhM
EiIBQhXhBGiAGfPTfLSeVFdFTbMTbNSfOSaOReCfQFeRTeSSiAGeVFdJTaNSaORJdXkPBmKKfTSgTEgNPqUHfQSgJOeCFoAFfSTf
NEaXBdJTcRSbHRgKPgLPpCOJdEkPBkQKeLTnLEbWOsQHeCTfQFmJFhRSfNEaXBbRTaNScPRaAObTOJeCfQFmJFfSThRSfNEdJTaN
SbHRJgUJmVHhCGhJGgHFhKFgSEhMElVBQdWkIIgRRqXOnLOeLEkSEeRTiAGbSTcNRcORqUOcKlFIsVRhSRmPPgTPkGIeLTfTEiDE
eSSiAGbOTbPSaURmSPHvHqDEoKCfDCkHMvILqEKiTBeFBeVFtQEuGEqNTmRScECaXBbOTcMSbDRaVMcVLHvEMeXLiHIgMHhCGhJG
vJFgSEhMEgPCQdWkIIgRRqXOnLOeLEkSEeRTiAGbSTcNRcORqUOcKlFIsVRhSRmPPgTPkGIeLTfTEiDEeSSiAGbOTbPSaURmSPHd
GcKIhXTlXGeLTgREdXkPBmKKhBSpSGfTShSERdEkPBkQKhXTlXGeLTgRERdVdWIhBSjAGfTShSERdXkPBmKKhBSjAGfTShSERrAG
hRSfNEaXBbITaTSbDRHeCfQFeVFfSThRSfNEfKTbOTcLScMSbDRHiHIgMHhCGhJGgHFhKFgSEhMElVBQdEdXBqNTmRScECfKTbOT
cLScMSbDRbQcQCkJTaLSaXBbSTbPSbDRHpRlXGdXSjPRkDBoXSpBKnEPiAGcHDcMScNRcORkFPHqHjAGbGRkEBtKTpBKrLObQTcQ
CiAGpXScHDbITbPSaUReIOHbQcQCiWTpXScHDbSTbPScNRHiMHtJGhFDhNChOBQuVvKElFPqTOdDIeBImSPqUOaVMcVLdHlMIlCT
lJSaOJdWRaSIbSTbPSbDRaWKHgTnLEoBPrEOdMJeAJkFPgNPeIObWOaJMaKMbXLdPLHbHaQJdWRdDMeBIaSIcNRjFMcVLaWKHfLe
DFfMSjQEcKRdDIaSIbPSaURaVMaWKHrKMvLLbCMvMLiCJhQIiMHhKFgSEhMEQkDkEBgNPbWOaWHlFPqTOaSKiBhEDkJTaLSaXBkG
TcJSdKRIvNhHFrSFgREuGEfBEjURjVRcSLeVFuOEiBDqNTcECcPJkGTdWRgWRaFNcTLIvNeDFsKFjQEtQEkTEiXRaQMuOEhEDmRS
cECuCJcJScKRaFNaGMIsANiCJiHIqOHmVHvJFpKEhUDgPChOBQbQcQCkJTdXBbNSuCJlMScKIbSTaTScNRcORoDrEObQCdFTdJJc
PJdHTeEIbITaURmMOHePcCBtLMvOLeGNkPKaXBbDRHdFcPJcITeEIaSIbITaURaWKHoDrEObQCdFTdJJcPJdHTeEIbITaURqUOHb
CMvMLoFMsHLfJNsWNgUJhQIgMHhUDhNCiIBQdEdXBqNTmRScECfKTbOTcLScMSbDRbQcQCkJTaLSaXBbSTbPSbDRHhEmFDdISkDB
aNSuCJgLPrEJmNOaSIcNRcORkFPgNPmMOaWKHiBhEDkJTeFBdJTcPJoBJcJSeEIhAPaSIbPSaURnUPaWKHkDkEBbTOaQJgXPdDMc
KIaSIcNRcORkFPgNPeIObWOjFMaWKHbQcQCkJTeFBcJSeEIaSIbSTbPSaURaWKHgUJiHIiMHhUDhNChOBQdEdXBqNTmRScECfKTb
OTcLScMSbDRbQcQCkJTaLSaXBbSTbPSbDRHpBoXKhBGlXGhESiXDcQSkBRiJRbQCiAGiWTcHDbSTaTScNRHpBtKKhXGiBTjVDbLR
oCGbQTcQCiAGpXScHDbITbPSaURHbQcQCiWTpXScHDbSTbPScNRHiMHsCGhUDhNChOBQkDkEBgNPbWOaWHlFPqTOaSKiBhEDkJTa
LSaXBkGTcJSdKRIvNhHFrSFgREuGEfBEjURjVRcSLeVFrRFlUFuOEiBDqNTcECcPJkGTdWRgWRaFNcTLIvNeDFsKFjQEtQEkTEiX
RaQMrRFlUFuOEhEDmRScECuCJcJScKRaFNaGMIaBNiCJiHIqOHmVHpJFpKEhUDhNChOBQdEdXBkKTkLSiAGeTTeUSeVFdFTbNSaO
RaBJvPGsAFdEdXBkKTkLSiAGeTTeUSeVFdFTbNSaORaBJtGGtDFNmAoDCoBPrEOmFmHDgLPbTOJvQPpEOpBKgKPaAOaBJlOGNiBh
EDiFTlISaSItKToXSdNKpBKlCTlJSeOJlOGNeHNbENgUJhQIgMHsCGhUDhNChOBQrMJrNIrOHkUTkVSgDRkWQqJPqKOqLNqMMsUL
AoXhESuIDdXSkPBkEoQBbTOeOJtWJaRNaSIkPBKkQkKTpBGfRTuBEKoQrQBrRFrSFhLFqGNfBEpONlRClNBdLMdNJbVLtXItEFtV
BKoCoTGdJTgKPeOJtWJaRNaSIpBGKoCpRGoXSdJTaNSeOJtWJaRNaSIKbITaTSkFPgNPeIObWOaHNaINaJMaKMbXLdPLuAKoXdXS
kPBlBcJIaSIhXThBGpBGdXSkPBKkQeCTfQFqEFhRSuBEKcXcCLrTLmXPmHDvRDmUPoDClKBgKPaAOdNJdCMtXIKpWrHCkQTbNStW
JkKTpBGKpNvSDpWTrHCkQTbNStWJKfKTbOTcLScMSmSPqUOaVMcVLuAKHpBoXKpRSoTGnCPjOSoCGeCFoAFkSEdGTdVSaSIfKTbO
TcLScMSgNPaWKHpBoXKpRSsFGiQQjOSoCGeCFkSEdGTdVSaSIfKTbOTcLScMSgMQaWKHhNlVQkPBkQKpNTvSDcQCfHTeFBdVSaSI
bSTbPSqOQaWKHoXcQStNCdVaSIcQStNCKkQfRTuBEKcXcALrTLmXPmHDvRDlRCmQPkEBdLMdNJgXPkIOtXIKfHeFBkQTdVSaSIkK
TpBGKpNvSDfHTeFBkQTdVSaSIKbSTbPSkFPgNPeIObWOaJMaKMdPLuAKHoXhESuIDdXSkPBfOpPJtWJdVShQQaSIdXSkPBKkQkKT
pBGfRTuBEKvHkSEuGEpNTvSDiKCoKCoRNlKBoXSkQTbULdNJdCMtXIqDEtSCKkQbMTpPJtWJhQQaSIkKTpBGKpNvDDkQTmKSbMTf
OSpPJtWJdVShQQaSIKbITaTSmVQbENaVMcVLuAKHbHJdWIcNHiAGlXGeVFhHFfNEgREcHDiXDcECbLCaXBbGBtTiKCaENtXIiMQa
WHtNCkDeKBcTLaSIkFPuAHfELkPBKpJlUFiHQtXIaHNaWHqEFKfHdXBoXSkQTmOTcMSaWHKgIhLFgNPcVLuAHqEFKvHiDEuGEfBE
iKCoKCoRNkHMsSBmKScTLaSIqDEtSCKbRTcRSgUQiCQgKPgLPdQNeONdLMdMMbULeALtWKcMaWHcQStNCkDeKBgXPaSIcVLuAHfE
LkPBKcIsGItXIcMSaWHhXThBGpBGfLSqEFKfHdXBkQTcITsGItXIcMSaWHKkQhXThBGpBGfLSqEFKoWrCOpFOhDMpHGoUFgTEjDM
eMMuGEfBEkFPgNPcVLuAHKdFTbMTbNSfOSoBPrEOaQMcSLtWKJaHjFHaVHvTNdDMbOjFHcITdDMIcAfELeKLkPBkQKpNTvSDcQCd
HTdVSIaIjFHaFNdDMImSHkDBgXPhAPaSIdFTbMTbNSfOSpQPbBNaQMcSLdNKJpFpBKoWOrCOsDGhDMpHGoUFgTEjDMeMMuGEfBEh
APcTLaSIoBPrEOaQMcSLdNKJkRaJHdBNjTMbWjFHaVHaDOdCMdDMIkRaKHdBNaGMImVbWHhQQaDOIpBoXKpRSoCGkGTcJSIaTbWH
lMSqTOIoTGgXPaSIdJTaNSpPQgKPgLPaAObTOaBNgVMdNKJlMtXIhESuIDkDeKBcTLaSIkFPuAHfELkPBKmOaWHeTTqEFKfHdXBk
QTlMStXImOTaWHKkQeTTqEFKoVrCOpFOoTGgOMhLFgTEjDMeMMuGEfBEgNPcVLuAHKdJTaNSgKPgLPbTOdLMdMMbULeALtWKJtTi
KCiHQtXIaHNaWHlGNtNCkDeKBgXPaSIcVLuAHfELkPBKpJlUFaENtXIiMQaWHvJQqEFKfHdXBoXSkQTmOTcMSaWHKoUhLFkFPcVL
uAHqEFKvUiDEuGEfBEoJDpDDoRNkHMsSBmKScVLuAHqDEtMDKbRTcRSnSQoBPaBNaQMcSLtWKJpFoVOpBKrCOoTGpHGgOMhLFgTE
jDMeMMuGEfBEgXPhAPcTLaSIgKPbTOdLMdMMbULdNKJbHJdKIcKIbDHaUHiAGlXGeVFhHFgREcHDiXDcECbLCkCBRoXcQStNCdXS
kPBgJhLFvVOsSBcTLaSIqEFkPBKlDaDIqTIgMQqUHvVOsSBcTLaSIkPBKkQeTTqEFfRTuBEKfHdXBoXSkQTmOTcMSaWHKgIhLFgN
PcVLuAHqEFKvWrXGpGGpHGiDEqGNuGEfBEmKScVLuAHuTGqDEKbRTcRSgUQiCQgKPgLPaAObTOdQNeONbULeALtWKcMaWHdXSkPB
bScMHhXThBGpBGdXSkPBKoAjHFoXSbSTcMHdXSkPBKcIsGItXIcMSaWHfRTuBEKfHdXBkQTcITsGItXIcMSaWHKkQhXThBGpBGfL
SqEFKoWrCOpFOhDMpHGoUFgTEjDMeMMfBEkFPgNPcVLuAHKdFTbMTbNSfOSoBPrEOaQMcSLtWKJaHjFHaVHvTNdDMbOjFHcITdDM
IkPkQKpNTvSDdXBdHTdVSlMSIaIjFHaFNdDMImSHhAPaSIdFTbMTbNSpQPbBNaQMdNKJpFpBKoWOrCOsDGhDMpHGoUFgTEjDMeMM
fBEhAPcTLaSIoBPrEOaQMcSLdNKJkRaJHdBNjTMbWjFHaVHaDOdCMdDMIkRaKHdBNaGMImVbWHhQQaDOIpBoXKpRSoCGkGTcJSIa
TbWHlMSqTOIoTGgXPaSIdJTaNSpPQgKPgLPaAObTOaBNgVMdNKJlMtXIdXSkPBbSjXHeCTfQFqEFdXSkPBKoCpRGoXSbSTjXHdXS
kPBKmOaWHfRTuBEKfHdXBkQTlMStXImOTaWHKkQeTTqEFKoVrCOpFOoTGgOMhLFgTEjDMeMMfBEgNPcVLuAHKdJTaNSgKPgLPbTO
dLMdMMbULtWKJoXcQStNCdXSkPBuFrSFhLFvVOsSBcVLuAHqEFkPBKhQqTIqOQmMHqUHvVOsSBcVLuAHkPBKkQeTTqEFfRTuBEKf
HdXBoXSkQTmOTcMSaWHKoUhLFkFPcVLuAHqEFKvNrRFrSFhLFiDEqGNuGEfBEmKScVLuAHtEFqDEKbRTcRSnSQoBPrEOaBNcSLtW
KJpFoVOpBKrCOoTGpHGgOMhLFgTEjDMeMMfBEgXPhAPcTLaSIgKPbTOdLMdMMbULdNKJbHJdKIcKIbDHaUHiAGlXGeVFhHFfNEgR
EcHDiXDcECbLCaXBbGBRlNsEBrXGpGGfVLlOGkMEeNMlVBiMQaHNaWHsFGlLDoQBgUQdQNdNJiHQhQQaENdBNdCMdDMbVLeBLaSK
eAdPLcRJbIHmLSaWHlCTdNJdGTdHTdVSlMScTLaSKIbTaBJeIObWOfGNeOdMJtWJaHNaINaKMuAKHcRbTJaTSeIObWOHbRbBJaBJ
bITbENHbTaBJeIObWObENHdGTdVSaDOvTNaGMtXKIbTaBJbWOfGNeOdMJtWJaHNaINaKMuAKHcRbTJaTSbWOHbTaBJbWObENHbRb
BJaBJbITbENHdGTdVSqTOvTNaGMtXKIeOcSJaINcULfOiCJcMSiMQgMQHcStWJcULuAKHgUcSJqOQcULHiCcSJiMQgMQcULHbMcS
JbOTcULHcStWJcVLuAKHkGTcJSlDQaFNeBLtXKIoEkEOkPBkQKpWTcQCfHTeFBfOSdNJkGTcJSkIOaSKIvUuGEpDDkHMeXLvXEoJ
DbABiMQaHNaWHlOGuOEkMEsJDgUQdQNdNJrJQaFNaGMcTLaSKIaOJcPJdWIcOHiAGlXGfNEgREcHDiXDbLCaXBbGBRlVoQBdQNdN
JiHQtXIkPBkDeKBgXPcTLaSIkPBKpKkMEgUQdNJaENtXIuBEKiBiNDtKTmKSiFTlMStXIKsDpHGgKPtWJcTLaSImWPpBGKoQwABv
SDfCDpONsTCeKBoXScTLaSItMDtVBKbOTaTSiMQgMQkFPgNPaHNaINbXLdPLuAKiWvSDmRStNCdETkPBoCeSGeUSqEFfSTuBEKiB
iNDmKSfOSdNJiFTtXIKsDpHGcSLtWJgXPaSImWPpBGKoSmBOoEOsROmEDjWMfCDmACePMsSBhAPcTLaSIKfKTbOTcLScMSmSPqUO
aVMcVLuAKHdQgVJaQJvTNdDMbMgVJcITdDMIwBvSDcQCbNSfOSaBJdBNIeOgVJaFNdDMIfCDtMDfDCtSCoBJhAPcTLaSIfKTbOTc
MSnUPfGNaVMcVLaWKHoSmBOoEOsROkPKmEDjWMfCDmACkDBePMsSBhAPcTLaSImSPqUOaVMcVLaWKHeHdLJdBNjTMbTgVJaQJaDO
dCMdDMIeHdMJdBNaGMInSbTJhQQaDOImKdUSkPKiTBkGTcJSIcRbTJlMSqTOIkDBgXPaSIbSTbPSqOQkFPgNPeIObWObENjFMaWK
HiWvSDbQTtNCaLSkPBoCeSGfPTqEFfMSuBEKiBiNDmKSbRTcRJdNJlMStXIKsDpHGgKPtWJcTLaSImWPpBGKoSmCOlWOsROmEDjW
MfCDjIMsTCkDBgXPhAPcTLaSIKbSTbPSkFPgNPbWOaKMbXLdPLuAKHlVoQBgUQdNJaENtXItINkPBkDsSBhAPcTLaSIkPBKpKkME
dQNdNJiHQtXIsXQuBEKiBiNDtKTmKSiFTlMStXIKsDpHGcSLtWJgXPaSImWPpBGKwBvSDfCDiKCfDCoRNsSBoXScTLaSItMDtSCK
bOTaTSmVQmSPbENcVLuAKHoSmCOlWOsROkPKmEDjWMfCDjIMsTCkDBeKBgXPhAPcTLaSIkFPbWOaKMbXLdPLaWKHaOJcPJdKIcKI
cNHpSGeDFhSEjUDiJCjPBRlVoQBdQNdNJiHQtXIkPBkElNBkIOaGMaSIkPBKpKkMEgUQdNJaENtXIuBEKpNhEDoXSkQTdHTlIStX
IKnIkOGaAOtWJaGMaSInHOpBGKoQwABvSDpDDpONlRClNBoXSaGMaSItMDtVBKbITaTSiMQgMQeIObWOaHNaINaJMaKMuAKtHcGD
iNDbJTcDCtNCdXSkPBeRrAGeCTfQFqEFhRSuBEKpWvGCkQTmKSbRTfOJdNJlIStXIKnIkOGaQMtWJkIOaSInHOpBGKcXcCLrTLmX
PmGDpDDmUPnFPoDClKBmNOaGMaSIKfKTbOTcLScMSmSPqUOaVMcVLuAKHdQdOJcSJvTNeBLfOdOJsGSeBLIwBtHDbQCdFTbMTaBJ
dBNIeOdOJaFNeBLIpDDtMDoKCtSCrEJmNOaGMaSIbOTcLScMSmMOfGNaVMcVLaWKHrTcCLkPKmXPcXLmGDpDDmUPnFPoDCkEBlKB
mNOaGMaSImSPqUOaVMcVLaWKHeHbUJdBNdTLgLdOJcSJlEPbVLeBLIeHeAJdBNcTLInSgLJhQQlEPIkPkQKfHTeFBkGTcJSIbRgL
JdHTlFPIkEBkIOaSIbSTbPSqOQkFPgNPeIObWObENcULaWKHtHcGDiNDcQStNCkJTkPBeRrAGfLSqEFfRTuBEKpNhEDkQTlJSdNJ
dHTtXIKnIkOGaAOtWJaGMaSInHOpBGKcXcALrTLmXPmGDpDDlRCmQPnAPkEBkIOmNOaGMaSIKbSTbPSgNPeIObWOaJMaKMdPLuAK
HlVoQBgUQdNJaENtXItINkPBkElKBmNOaGMaSIkPBKpKkMEdQNdNJiHQtXIsXQuBEKpNhEDoXSkQTdHTlIStXIKnIkOGaQMtWJkI
OaSInHOpBGKwBvSDpDDiKCoKCoRNlKBoXSaGMaSItMDtSCKbITaTSmVQqUObENaVMuAKHrTcALkPKmXPcXLmGDpDDlRCmQPnAPkE
BlNBkIOmNOaGMaSIgNPeIOaJMaKMdPLaWKHiEJgWIcNHpSGeVFhHFfNEgREjUDcECbLCaXBbGBRoXhESuIDdXSkPBkElNBkIOaGM
aSIkPBKkQkKTpBGfRTuBEKpNhEDoXSkQTdHTlIStXIKiCoBJlDQlEIlFIsDPkOGaGMaSIpBGKoQwABvSDpDDpONlRClNBoXSaGMa
SItMDtVBKbITaTSiMQgMQkFPgNPeIObWOaHNaINaJMaKMlItXIdXSkPBlBcJIhXThBGpBGdXSkPBKkXaNJbQTcDCtNCdXSkPBKbM
dNJeCTfQFqEFhRSuBEKpWvGCkQTmKSbRTfOJdNJlIStXIKdOeBLbMJlBIaSIkKTpBGKcXcCLrTLmXPmHDpDDmUPnFPoDClKBmNOa
GMaSIKfKTbOTcLScMSmSPqUOaVMcVLuAKHdQdOJcSJvTNeBLfOdOJsGSeBLIwBtHDbQCdFTbMTaBJdBNIeOdOJaFNeBLIpDDtMDo
KCtSCrEJmNOaGMaSIbOTcLScMSmMOfGNaVMcVLaWKHrTcCLkPKmXPcXLmHDpDDmUPnFPoDCkEBlKBmNOaGMaSImSPqUOaVMcVLaW
KHeHbUJdBNdTLgLdOJcSJlEPbVLeBLIeHeAJdBNcTLInSgLJhQQlEPIkPkQKfHTeFBkGTcJSIbRgLJdHTlFPIkEBkIOaSIbSTbPS
qOQkFPgNPeIObWObENcULaWKHlJdNJcQStNCdHcJIhXThBGpBGcQStNCKoXcQStNCKdHtXIfRTuBEKpNhEDkQTlJSdNJdHTtXIKe
AdTLkXJtWJdHIkKTpBGKcXcALrTLmXPmHDpDDlRCmQPnAPkEBkIOaGMaSIKbSTbPSgNPeIObWOaJMbXLdPLuAKHoXhESuIDdXSkP
BkElKBmNOaGMaSIkPBKkQkKTpBGfRTuBEKpNhEDoXSkQTdHTlIStXIKpPpQJoBJhQQlFIsDPkOGaQMtWJpBGKwBvSDpDDiKCoKCo
RNlKBoXSaGMaSItMDtSCKbITaTSmVQmSPqUObENaVMuAKHrTcALkPKmXPcXLmHDpDDlRCmQPnAPkEBlNBkIOaGMaSIgNPeIObWOa
JMaKMdPLaWKHiEJgWIcNHiAGlXGeVFfNEgREcHDiXDcECbLCaXBbGBReKsEBrXGsOGeMMlOGkMEsPLlVBiMQaHNaWHsFGlLDoQBg
UQdQNdNJiHQhQQaENdBNdCMdDMbVLeBLaSKoWqXOnLOuBEtKKjGTfQFmJFjNTfSTiDElJSdNJdHTdVSlMSqTOaSKIaAaBJmMOfGN
eOeAJtWJaHNaINdPLuAKHbRaAJbITmMOHcRbBJaBJaTSbENHaAaBJmMObENHbTaBJeIObWObENHdGTdVSaDOvTNcTLtXKIbTaBJb
WOfGNeOeAJtWJaHNaINdPLuAKHbRbTJbITbWOHgLaBJgNPbENHcRbBJaBJaTSbENHdGTdVSlFPqTOvTNcTLtXKIeOdOJcSJaINcV
LbMiCJbOTiMQgMQHaQtWJjFMuAKHgUdOJqOQcVLHiCdOJcSJiMQgMQcVLHfOdOJcSJcMScVLHkGTcJSlDQaFNdDMeBLtXKIvLcVL
fOJbOHcMSaWHbMTdNJkGTcJSeBLaSKIvUtQEfCDvILvEMvXEoJDbABiMQaHNaWHlOGuOEkMEsJDgUQdQNdNJrJQaFNaGMcTLaSKI
iEJdWIbDHaUHjAGhVFhSEjVDjPBRtTiKCaENtXIiMQaWHtNCkElNBaGMaSIeIOuAHjEMkPBKpJlUFiHQtXIaHNaWHqEFKdEdUBtK
TmKSbOTmLSaWHKgJkAFbWOaVMuAHqEFKvWrXGsOGkOGiDEqGNtQEkTEmKSaVMuAHuTGqDEKbMTcRSgUQiCQaAObTOdQNeONdLMdM
MtWKbOaWHbQTtNCkElNBkIOaSIaVMuAHjEMkPBKlItXIkLSpBGKdEdUBmKSlIStXIbOTaWHKmKkLSpBGKjBhTLfVLwCLkOGnCPuF
FnDPnLEtQEkTEeIObWOaVMuAHKdFTbMTbNSfOSoBPrEOaQMcSLtWKJaHcUHcVHvTNeBLcMcUHsGSeBLIqAmDCiMQgMQbEHtHDbQC
dGTdBNIaIcUHaFNeBLIqUHiVDsJDhOQkEBkIOmNOaSIdFTbMTbNSfOSgUQiCQpCObBNcSLdNKJwCjBLpBKhTLfVLnIGkOGnCPuFF
nDPnLEtQEkTEmNOaGMaSIoBPrEOaQMcSLdNKJkRbXHdBNdTLgNcUHcVHlEPbVLeBLIkRdPHdBNcTLImVgNHhQQlEPIpBtKKqHTrA
GkGTcJSIbIgNHdHTlFPIpUGkIOaSIdJTaNSpPQgKPgLPaAObTOaBNdOLdNKJdHtXIiBTuIDlBcJIhXTeSGpBGeUSqEFKkElNBaGM
aSIeIOuAHjEMkPBKdEdUBmKSdHTtXImLSaWHKeJhTLfVLwCLnJPpUGkAFnDPnLEtQEkTEbWOaVMuAHKdJTaNSgLPaAObTOdLMdMM
bULeALtWKJtTiKCiHQtXIaHNaWHlGNtNCkElNBkIOaSIaVMuAHjEMkPBKpJlUFaENtXIiMQaWHvJQqEFKdEdUBtKTmKSbOTmLSaW
HKuFkAFeIOaVMuAHqEFKvNrRFsKFkAFiDEqGNtQEkTEmKSaVMuAHtEFqDEKbMTcRSnSQrEOaBNaQMtWKJwCpBKeJLhTLfVLnJPpU
GkOGkAFnDPnLEtQEkTEkIOmNOaGMaSIgLPaAOdLMbULeALdNKJbHJgWIcOHjAGeDFsVEjVDiJCkCBRtKiBTuIDdETkPBkDoQBgLP
eOJtWJaRNaSIkPBKmKkLSpBGfMSuBEKoQrQBrRFsKFkAFqGNkTEpONsTCeKBbULdNJdCMtXItEFtVBKrApUGaNSaAOeOJtWJaRNa
SIpBGKqHrAGtKTdJTaNSeOJtWJaRNaSIKbITaTSkFPgNPeIObWOaHNaINaJMaKMbXLdPLuAKtKdETkPBkGkNIaSIkLSpBGdETkPB
KmKeUSqEFKsRoSOmBOmFDjWMwDDmACePMsSBgKPaAOdNJbVLtXIKpVbKCkQTmKSkGTkNIaSIkLSpBGKqHrAGjNTiDEtKTdGTdVSa
SIKfKTbOTcLScMSmSPqUOaVMcVLHpUpBGoWOtKKqHTrAGfQFmJFjNTiDEdGTdVSaSIfKTbOTcLScMSbWOaWKHlVkPBmKKiNShNQd
UStHDbQCiTBdGTaSIbSTbPSqOQaWKHtKbQTtNCkGlMIkLSpBGbQTtNCKmKfMSuBEKsRoSOmCOmFDjWMwDDjIMsTCkDBbULdNJgXP
kIOtXIKnMdUBkQTmKSkGTlMIkLSpBGKqHrAGjGTmJFtKTdFTbNStWJKbSTbPSkFPgNPeIObWOaKMbXLdPLuAKHtKiBTuIDdETkPB
bMpPJtWJdGThQQaSIdETkPBKmKkLSpBGfMSuBEKrUrVBpJFgJFiRQvKEhNQmACsMBkDBgKPdNJkIOtXItEFtVBKmKfOSpPJtWJhQ
QaSIkLSpBGKpLiNDkQTmKSbMTfOSpPJtWJdGThQQaSIKbITaTSmVQmSPqUOuAKHbHJdWIcNHjAGeDFhSEjVDiJCjPBRtKiBTuIDd
ETkPBkDeKBgXPcTLaSIkPBKmKkLSpBGfMSuBEKiBiNDtKTmKSiFTlMStXIKiCrEJlDQaDIqTInIOpHGcTLaSIpBGKoQwABvSDfCD
pONsTCeKBoXScTLaSItMDtVBKbOTaTSiMQgMQkFPgNPeIObWOaHNaINbXLdPLiFtXIdETkPBkGkNIkLSpBGdETkPBKtKdETkPBKf
OdNJeUSqEFKiBiNDmKSfOSdNJiFTtXIKpVbKCkQTmKSkGTkNIkLSpBGKoSmBOoEOsROmFDjWMfCDmACePMsSBhAPcTLaSIKfKTbO
TcLScMSmSPqUOaVMcVLHdQgVJaQJvTNdDMbMgVJcITdDMIwBvSDcQCbNSfOSaBJdBNIeOgVJaFNdDMIfCDtMDfDCtSCoBJhAPcTL
aSIfKTbOTcMSnUPfGNaVMcVLaWKHeHdLJdBNjTMbTgVJaQJaDOdCMdDMIeHdMJdBNaGMInSbTJhQQaDOImKdUSkPKiTBkGTcJSIc
RbTJlMSqTOIkDBgXPaSIbSTbPSqOQkFPgNPeIObWObENjFMaWKHbRcRJdNJlMStXIbQTtNCkGlMIkLSpBGbQTtNCKtKbQTtNCKlM
tXIfMSuBEKiBiNDmKSbRTcRJdNJlMStXIKnMdUBkQTmKSkGTlMIkLSpBGKoSmCOlWOsROmFDjWMfCDjIMsTCkDBgXPcTLaSIKbST
bPSkFPgNPbWOaKMbXLuAKHtKiBTuIDdETkPBkDsSBhAPcTLaSIkPBKmKkLSpBGfMSuBEKiBiNDtKTmKSiFTlMStXIKpPpCJrEJhQ
QqTInIOpHGcSLtWJpBGKwBvSDfCDiKCfDCoRNsSBoXScTLaSItMDtSCKbOTaTSmVQmSPqUObENcVLuAKHoSmCOlWOsROkPKmFDjW
MfCDjIMsTCkDBeKBgXPcTLaSIkFPgNPbWOaKMbXLdPLaWKHaOJcPJdKIcKIcNHjAGeDFhSEjVDiJCjPBReKsEBrXGsOGeMMlOGkM
EsLLlVBiMQaHNaWHsFGlPCoQBgUQdQNdNJiHQhQQaENdBNdCMdDMbVLeBLaSKqEtKKjGTfQFmJFjNTfSTiDElJSdNJdHTdVSlMSa
SKIaAaBJmMOfGNeOeAJtWJaHNaINdPLuAKHbRaAJbITmMOHcRbBJaBJaTSbENHaAaBJmMObENHbTaBJeIObWObENHdGTdVSaDOvT
NcTLtXKIbTaBJbWOfGNeOeAJtWJaHNaINdPLuAKHbRbTJbITbWOHgLaBJgNPbENHcRbBJaBJaTSbENHdGTdVSlFPqTOvTNcTLtXK
IeOdOJcSJaINcVLbMiCJbOTiMQgMQHaQtWJjFMuAKHgUdOJqOQcVLHiCdOJcSJiMQgMQcVLHfOdOJcSJcMScVLHkGTcJSlDQaFNd
DMeBLtXKIvLcVLfOJbOHcMSaWHbMTdNJkGTcJSeBLaSKIvUtQEfCDvILhIMvXEoJDbABiMQaHNaWHlUFuOEkMEsJDgUQdQNdNJrJ
QaFNaGMcTLaSKIiEJdWIbDHaUHjAGeDFhSEjVDiJCjPBRtKbQTtNCdETkPBgJhLFfVLbWOuAHqEFeLEdETkPBKlDlEIlFIgMQmSH
uJPlKBaGMaSIkPBKmKeUSqEFfMSuBEKdEdUBtKTmKSbOTmLSaWHKgJkAFbWOaVMuAHqEFKvWrXGsOGkOGiDEqGNtQEkTEmKSaVMu
AHuTGqDEKbMTcRSgUQiCQgKPgLPaAObTOdQNeONdLMdMMbULtWKbOaWHdETkPBbObPHkLSpBGdETkPBKeBcULlBIaSIbOHdETkPB
KlItXIfMSuBEKdEdUBmKSlIStXIbOTaWHKmKkLSpBGKjBhTLfVLwCLkOGnCPuFFnDPnLEkTEeIObWOaVMuAHKdFTbMTbNSfOSoBP
rEOaQMcSLtWKJaHcUHcVHvTNeBLcMcUHsGSeBLIvUkSEfCDvILfKTbEHvSDdXBdVSlMSdBNIaIcUHaFNeBLIqUHtQEkTEmNOaGMa
SIqDEtMDdFTbMTbNSfOSpCObBNaQMcSLdNKJwCjBLpBKhTLfVLnIGkOGnCPuFFnDPnLEkTEmNOaGMaSIoBPrEOaQMcSLdNKJkRbX
HdBNdTLgNcUHcVHlEPbVLeBLIkRdPHdBNcTLImVgNHhQQlEPIpBtKKqHTrAGkGTcJSIbIgNHdHTlFPIpUGkIOaSIdJTaNSpPQgKP
gLPaAObTOaBNdOLdNKJdHtXIdETkPBsQbPHeUSqEFdETkPBKdTdPLdHIsQHuAHdETkPBKmLaWHfMSuBEKdEdUBmKSdHTtXImLSaW
HKlBcJIhXTeSGpBGeUSqEFKeJhTLfVLwCLnJPpUGkAFnDPnLEkTEbWOaVMuAHKdJTaNSgLPaAObTOdLMbULeALtWKJtKbQTtNCdE
TkPBuFrSFhLFfVLeIOuAHqEFeLEdETkPBKhQlFIqOQnUHmSHuJPlKBaVMuAHkPBKmKeUSqEFfMSuBEKdEdUBtKTmKSbOTmLSaWHK
uFkAFeIOaVMuAHqEFKvNrRFsKFkAFiDEqGNtQEkTEmKSaVMuAHtEFqDEKbMTcRSnSQoBPrEOaBNaQMcSLtWKJwCpBKeJLhTLfVLn
JPpUGkOGkAFnDPnLEkTEkIOmNOaGMaSIgLPaAOdLMbULeALdNKJbHJgWIcOHjAGeDFhSEjVDiJCjPBRfWJfXIgAHrMJrNIrOHkUT
kVSgDRqJPqKOqMMsULAeCmJFhHFfSThRSfNEbHRnTJbOTcMSaURiMQgMQeCeVFhHFbMTcPRgUJiCQrEJmNOaSIbOTbDRiMQgMQmM
OaWKHfPeVFfRTgREdWRqPIbSTcNRcORmVQHfLeDFfMSnQReLEbITbPSaURHeThHFfSTfNEbHRnTJbOTaURiMQgMQHgKJgXIkFHrD
FnCFqSEnDEhOiHQfHBkGIbSToGHdFTgUQiCQhOiMQfHBkGTqPIbSHdJTnSQJgJsNOvNEeCFrRFtEFqDEbRTaAObTOaBNdNKJvPNg
KJlEIlFInUHmSHwEGnJGrDFnCFmPEkDBPkIqXOnLOkGIkNImLSoGHeLEdFTbMTcRSgUQiCQaAObTOvNoAFkSEbSToGHrSFtEFeLE
qDEdFTgUQiCQcSLdNKJjXeIHqXOnLOlISqPIbSHeLEdJTfOSnSQrEOJnBhSRvNEeCFrRFtEFqDEbRTcPRaBNdNKJfMmLSoGHeLEd
FTaNSgUQiCQJqGNfVLgKJlFInUHmSHrDFnCFqSEnDEPeSjAGfQShHRhKFhOQkEBiGRmNOgHFkGIfKTbOTcLScMSqOQqUOlAqACoD
CdJTgUJiCQrEJmNOaSIfKTiMQgMQqUOaWKHnLbTOkIOeLEnSJqPIbITmVQmMOHkIqXOnLOeLEqPIbITmVQqUOHvLeBLfOJaOJkGI
lISdWRqPIfKTbOTcLScMSbDRmVQcVLHbQoDCaAOfRTgREdJJlHJlISdWRqPIbSTcMScNRcORmVQqUOHfTfLShKFeLEkSEbQTtTCh
QQaSIbITbPSmVQaWKHpQJoBJgXIgNHnJGmTFqSEnDEmUCkDBPiHkIInHOnIOhOQkEBhQQmNOhXGkGIfKTbOTqOQqUOdGlDIdJTgU
JiCQrEJmNOaSIfKTiMQgMQqUOaWKHnLbTOkIOeLEnSJqPIbITmVQmMOHkIqXOnLOeLEqPIbITmVQqUOHvLeBLfOJaOJkGIlISdWR
qPIfKTbOTcLScMSbDRmVQcVLHfPeVFfRTgREdWRqPIbSTcNRcORmVQHfLeDFfMSnQReLEbITbPSaURHpQJoBJgXIgNHwEGnJGrDF
nCFqSEnDEkDBPlViHQdEBdJTnTJkGIfKTbOTiMQgMQlVgUQiTBdJJkGTqPIbSTmVQHrLkEOwBDtMDbJCiKCtSCbFBbITeIObENaW
KHoRNpQJoBJlEIlFIkFHmXDnFCnABPaOnSJgWRiHQrJIaSIaURiMQgMQaWKcRaOJcPJdVSgWRrJIaTSaURiMQgMQHaBdBNdFJdGT
eBIaSIfKTfGNcVLaWKHfHjSBdFTnSJrJQdBIbSTmVQbENHgRcPRcSJeBLeLEkSEiBTmHDcITkIOdBIaSIaUReIObWObENcULaWKH
eHNvLLgLJhAIkFHnDEmXDsMBkDBPfPeVFfSTfNEqNTiJRlPCkJTjPRbABaHNaVHjICePBgWhHRcIIeCFoAFfSTfNEkJTbGBqFRiG
RaSIaWKkPKbOTiLRaKHjEBMnSrEJrJQqTInIOhXGfKTiMQeIOaVHMcMcUHfQScCLeCFoAFfSTjOSfNEgREbGBwFLqFRdVSiGRaSI
aWKkPKbOTiLRaKHlNBMeHNaRNaGMvMLgLJhAIkFHwEGnJGrDFnCFqSEnDEsMBkDBPdEaMBdFTiERnSJdGTdHTcKRiHQhQQdEdXBd
FTbNSnSJdGTdHTdVSlMSiHQhQQIcRcPJbPSbDRiMHgMQaWHkXJkGTlMSgWRrJQaSKIhEcDSoECkEOcFDbFBcITcJSkIOIgLJgXIn
UHmSHnEDmACnABPtToDChOQkEBaAOkXJfKTbOTgMQqUObJiJChPRnSJbITaURmVQHgUaAJhMQvKEoDOeLEbJCbITmVQqUOHoDaAO
bJCdFJbMTnSJfKTbOTmVQqUOHbQrICbRTcPRgUJrJQlBIbSTcNRmVQHgKJhAIgNHnDEnFCkDBPkImHOkNIcFDlJSnTJfKTaTSiMQ
gMQeIObWOdXlVBaNSgUJiCQrEJmNOaSIcLScMSiMQgMQmMOaWKHdBeBIaBNvLLnTJaSIiMQgMQfGNcVLaWKHbQoDCbFTkEBaAOlH
JlISqPIbSTcMSmVQqUOHbJiJChPRnSJhQQaSIbITaURqOQaWKHiBhEDbJTcQClJSnTJbOTbPSiMQgMQHgKJgXIkFHnEDnFCnABPl
ViHQdEBdJTnTJkGIfKTbOTiMQgMQlVgUQiTBdJJkGTqPIbSTmVQHcHrLDiJRkEOwBDtMDbJCiKCtSCbFBbITaUReIObENaWKHoRN
pQJoBJlEIlFIkFHnEDnFCnABPdEaMBdFTiERnSJdGTdHTcKRiHQhQQdEdXBdFTbNSnSJdGTdHTdVSlMSiHQhQQIcRcPJbPSbDRiM
HgMQaWHkXJkGTlMSgWRrJQaSKIcNeIHjVRkEOcFDbFBcITcKRkIOmNOIgLJgXInUHmSHnEDnABPiAlOGeVRlUFbHRdQNaQJvEGhI
FjPnGRlOGnBRlUFbFBdFTbHRdQNaQJhDGgOFMiBhEDbQTcQCfHTiUBdXSoXSpBKbFBdFTcRSaQJkOGMdBbENrXNcIIfKHqHGcFTj
VDiGRaSIpARdNKpBKhPRdMJhDGMfLeJFiDSuGEfBEfCLvWEwGDoCGwHGiBTjVDdVSiGRaSItMDwILpARdNKpBKhPRdMJsOGkOGkA
FtQEMaRNvMLkRNaVMgKJhAIgNHsDGgTEnEDnFCnABPrMJrNIrOHgBTkVSoHRkWQoIPqMMsULAoXhESuIDdXSkPBfOeAJtWJdVSvM
LaSIdXSkPBKqFnGRpBGnQRuBEKjWjIMuXMhFQmFDlLDlPCiIQkDBdQNdNJiHQgXPtXIKqFiEReAJtWJvMLaSInGRpBGKvDiXDmKS
qFRfOSiEReAJtWJdVSvMLaSIKaTSbDRiMQgMQkFPgNPaHNaINaKMbXLdPLuAKpHpBGfALoXKpRSlXGeVFjOSgREdVSdWRaSIcLSc
MScNRcORcVLaWKHoXdXSkPBcJeEIaSInGRpBGdXSkPBKqFnBRqEFKjWjIMuXMhFQmFDlLDlPCiIQkDBdQNdNJiHQgXPtXIKvGbLC
mKSqFRcJSeEIaSInGRpBGKpRlXGjOSgREoXSdVSdWRaSIKcLScMScNRcORiMQgMQkFPgNPaHNaINaKMHoXcQStNCcJgWInGRpBGc
QStNCKqFnQRuBEKjWePMuXMhFQmFDlLDgPQmACbABgUQgKPdNJaENtXIKiUbGBmKSqFRcJSgWInGRpBGKpRlXGjHShHFoXSbNSbH
RtWJKbPSaURmVQmSPbENaVMuAKHsSkPBqFKiXRsLLbGRvSDcQCeFBdVSaSIbPSaURdPLaWKHoXhESuIDdXSkPBkEeKBvLLtWJmNO
aSIfELkPBKqFnGRpBGnQRuBEKjWePMuXMhFQmFDlLDgPQmACbABgUQgKPdNJaENtXIKhAeBIwJPpCJvLLtWJmNOaSIKcMSbDRmVQ
mSPqUObENaVMcVLuAKHdFJdGIfKHhXGoCGeCFoAFeLEkSEcFDpNDbJCpWCbFBfHBoDfDCbVLtXIeIOaWHtNClVlNBaGMaSIiMQuA
HjEMkPBKgJhLFkIOtXIbXLaWHqEFKdXbGBoXSqFRcMSiLRaWHKpJkAFgMQaVMuAHqEFKmEmGDmHDvQPpEOwKDtDNkAFgREpKEtFN
qGNtQEkTEqFRgMQaVMuAHtMDKfOSaORgUQiCQgKPgLPaAObTOdQNeONdLMdMMbULeALtWKaHcUHcVHvTNeBLgNqUHlEPmNOIvBvU
EhIMhLFuGEvSDdVScTLIfCDvILlKBaGMaSIqDEbNSfOSgKPgLPpCObBNdMMcSLdNKJcMaWHcQStNClVlNBaGMaSIiMQuAHjEMkPB
KiGtXInGRpBGKdXbGBqFRiGRtXIcMSaWHKqFnGRpBGKnJnDPvQPsFGtDNkAFpKEtFNqGNtQEkTEgMQaVMuAHKbNSfOSbHRiERgUQ
iCQgLPdQNeONdLMdMMtWKJvQnJPpBKnDPsFGkOGtDNkAFpKEtFNqGNtQEkTEiHQhQQaGMaSIgUQgLPdQNeONdLMdNKJlMtXIhESu
IDkNcKIhBSjAGpBGnBRqEFKlVlNBiHQaSIaVMuAHjEMkPBKdXbGBqFRlMStXIiLRaWHKnCnDPvQPtGNkOGwLFpKEtFNqGNtQEkTE
iMQgMQaVMuAHKaNScPRnSQoBPaBNaQMtWKJkRbXHdBNdTLfGdPHdBNcTLIaTcUHcVHlMSbVLeBLIpBoXKpRSlXGcJScKRImVHkOG
hQQaGMaSIaNScPRpPQaBNaQMdOLdNKJoDfDCkIOtXIbXLaWHlSLtNClVlNBiHQaSIaVMuAHjEMkPBKgJhLFbVLtXIeIOaWHrFOqE
FKdXbGBoXSqFRcMSiLRaWHKwLkAFiMQaVMuAHqEFKqBmICoDCvQPpEOqCCtGNkOGgREpKEtFNqGNtQEkTEqFRiMQgMQaVMuAHtSC
KfOSaORnSQoBPrEOaBNaQMcSLtWKJvQpBKnCPnDPsCGtGNkOGwLFpKEtFNqGNtQEkTEhQQaGMaSInSQoBPaBNaQMdNKJdFJcIIkG
IbIHbSHhXGoCGeCFoAFkSEcFDpNDbJCpWCnMBToXcQStNCdXSkPBgJkAFrCOaVMuAHqEFfTEiDEdXSkPBKlMlEIuJPlKBoXSaGMa
SIdXSkPBKqFnBRqEFnQRuBEKdXbGBoXSqFRcMSiLRaWHKpJkAFgMQaVMuAHqEFKcQfDCwMLrWCwNGsOGtDNkAFjOSgREtFNqGNkT
EoXSqFRaVMuAHuTGKcRSaORgUQiCQgKPgLPaAObTOdQNeONdLMdMMbULeALtWKaHcUHcVHvTNeBLgNqUHlEPmNOIvQpBKpHGtFNq
GNfBEdBNcTLInJPnDPsFGpKEiHQhQQaSIgUQgKPgLPpCObBNcSLdNKJcMaWHdXSkPBcMaUHnGRpBGdXSkPBKlEuJPlKBkNIaGMaS
IdXSkPBKiGtXInQRuBEKdXbGBqFRiGRtXIcMSaWHKqFnGRpBGKnJnDPvQPsFGtDNkAFpKEtFNqGNkTEgMQaVMuAHKbNSfOSbHRiE
RgUQiCQgKPgLPdQNeONdLMdMMtWKJvQnJPpBKnDPsFGkOGtDNkAFpKEtFNqGNkTEiHQhQQaGMaSIgUQgLPdQNeONdLMdNKJlMtXI
dXSkPBjXaUHnBRqEFdXSkPBKnUuJPlKBjXHaVMuAHdXSkPBKiLaWHnQRuBEKdXbGBqFRlMStXIiLRaWHKkNcKIhBSjAGpBGnBRqE
FKnCnDPvQPtGNkOGwLFpKEtFNqGNkTEiMQgMQaVMuAHKaNScPRnSQoBPaBNaQMtWKJkRbXHdBNdTLfGdPHdBNcTLIaTcUHcVHlMS
bVLeBLIpBoXKpRSlXGcJScKRImVHkOGhQQaGMaSIaNScPRpPQaBNaQMdOLdNKJoXcQStNCdXSkPBgJkAFrCOaVMuAHrFOqEFfTEi
DEdXSkPBKcMnUHuJPlKBoXSaVMuAHdXSkPBKqFnBRqEFnQRuBEKdXbGBoXSqFRcMSiLRaWHKwLkAFiMQaVMuAHqEFKqBmICoDCvQ
PpEOqCCtGNkOGgREpKEtFNqGNkTEqFRiMQgMQaVMuAHtSCKfOSaORnSQoBPrEOaBNaQMtWKJvQpBKnCPnDPsCGtGNkOGwLFpKEtF
NqGNkTEhQQaGMaSInSQoBPaBNaQMdNKJdFJcIIkGIbIHbSHhXGoCGeCFoAFeLEkSEbJCpWCbFBfHBTsEsOGpGGpHGeMMfBEkEBoQ
BeIObXLaWHpUGpTNwDDeKBaAObULdNJkIOmNOaENdBNdCMdDMbVLeBLaSKaQeAJjFMdPLaObTJbDReIObWOHaQtWJjFMuAKHaAaQ
JmMOjFMHbTaQJeIObWOjFMHcRaQJaTSjFMHaQeAJaVMdPLHaQtWJaVMuAKHdVSdWRaDOdDMcTLtXKIhIkTMuBEoXKjHSeVFhHFjO
ShRSgREhPRdNJlMSdWRgWRdCMaSKIeAdPLiEJcMHcORaWHfOSbULdNJcJScKRdTLaSKIgLcSJkFPgNPcULeOeAJtWJaINbXLdPLu
AKHfOdOJcMScVLHiEgLJcORkFPgNPHcJScKRlEPaFNdTLtXKIvUvKEtQEoJDfCDoRNsSBeIObXLaWHvEMpHGuGEfBEmHDaAObULd
NJqTOaFNaGMcTLaSKIgLcSJgNPcULeOeAJtWJaINbXLdPLuAKHgLcSJgNPcVLHiEgLJcORgNPHfOdOJcMScVLHcJScKRlFPaFNdT
LtXKIbRJdJJdGIbOHhXGoCGoAFeLEkSEcFDpNDbFBfHBTkEeKBbULdNJkIOtXIkPBlVlNBiHQaGMaSIkPBKnLfBEaAOdNJbVLtXI
uBEKiNjVDpARmKSlMSiGRtXIKsCkOGgUQtWJaGMaSItJQpBGKmIlWOmDCuEDiVDsJDqACtTClVBpARiHQhQQaSItMDtSCKaTSbDR
iMQgMQeIObWOaJMaKMbXLdPLuAKdQdOJcSJvTNeBLgLrEJlEPmNOIvUiDEpDDfCDkHMsSBdVScTLIuGEfBEeXLkOGtMDaGMaSIcL
ScMSkFPgNPmMOfGNaKMcVLaWKHvScHDiXDcDScECtNCjPRkPBeSlXGfQSeVFqEFhSRuBEKbKkBCmKSqFRcRSiEJdNJiGRtXIKsCk
OGgUQtWJaGMaSItJQpBGKmXmQPnAPwOPiVDfJNpDDsWNlRClVBiHQhQQaGMaSIKcLScMScNRcORiMQgMQgNPaINaJMaKMuAKHmXm
QPnAPwOPkPKiVDfJNpDDsWNlRClVBlNBiHQhQQaGMaSIiMQgNPaINaJMaKMaWKHvScHDiXDiJRtNCaLSkPBeSlXGeDRqEFfMSuBE
KiNjVDmKShPRdNJlMStXIKsCkOGaQMtWJiHQaSItJQpBGKmXmUPnFPwOPiVDfJNpDDtTCeGNlKBhQQaGMaSIKbPSaURmVQmSPbEN
aVMuAKHeHbUJdBNdTLbBeAJdBNcTLIcRdOJcSJlMSbVLeBLImKdUSkPKaMBcJScKRIlKBnSJhQQaGMaSIbPSaURqOQbENaVMcULa
WKHkEeKBaAOdNJbVLtXIfELkPBlVlKBhQQaGMaSIkPBKnLfBEbULdNJkIOtXIqXOuBEKiNjVDpARmKSlMSiGRtXIKsCkOGaQMtWJ
iHQaSItJQpBGKoErGOwPBuEDiVDsJDtTCrUBlVBpARhQQaSItMDtVBKaTSbDRmVQqUOaVMcVLuAKHmXmUPnFPwOPkPKiVDfJNpDD
tTClVBeGNlKBhQQaGMaSImVQmSPbENaVMaWKHbRJdJJcIIkGIfKHqHGfPFfSEpLDbQCdEBTkEeKBbULdNJkIOtXIkPBkDoQBgXPa
FNaSIkPBKnLfBEaAOdNJbVLtXIuBEKhEiXDoXSqFRlISgWRtXIKsDlOGgKPtWJaFNaSImWPpBGKmIlWOmDCuEDmEDmFDqBCmACkD
BpARgXPhAPaSItMDtSCKcMSbDRkFPgNPeIObWOaHNaINbXLdPLuAKdLdOJcSJjTMeBLiCrEJlDQmNOIvUgREpDDfCDePMsSBdWRj
TMcTLIuGEfBEeXLlOGtMDaFNaSIcNRcORiMQgMQmMOaINjFMcVLaWKHpXuEDjKRtNCdXSkPBrAjAGnBRqEFhRSuBEKhEiXDqFRiE
RdNJlIStXIKsDlOGgKPtWJaFNaSImWPpBGKjWjIMuXMhFQmEDoJDlPCiIQhOQkDBgXPhAPaFNaSIKcLScMScNRcORgMQkFPgNPaH
NaINaKMuAKHjWjIMuXMkPKhFQmEDoJDlPCiIQhOQkDBoQBgXPhAPaFNaSIgMQkFPaHNaINaKMaWKHpXuEDcQStNCjRRkPBrAjAGf
LSqEFnQRuBEKhEiXDqFRcRSaOJdNJgWRtXIKsDlOGaBNtWJgXPaSImWPpBGKjWePMuXMhFQmEDoJDgPQhNQmACbABhAPaFNaSIKb
PSaURmVQmSPbENaVMuAKHrKbUJdDMdTLgVeAJdDMcTLIaOdOJcSJgWRbVLeBLIkPuXKiIQhOQkEBhQQkIOIjWMePMoJDbABoBJhA
PaFNaSIaURgMQnUPeIObWObENaVMcULaWKHkEeKBaAOdNJbVLtXIfELkPBkDbABhAPaFNaSIkPBKnLfBEbULdNJkIOtXIqXOuBEK
hEiXDoXSqFRlISgWRtXIKsDlOGaBNtWJgXPaSImWPpBGKoErGOwPBuEDmEDmFDmACsMBkDBpARhAPaSItMDtVBKcMSbDRmSPqUOb
ENcVLuAKHjWePMuXMkPKhFQmEDoJDgPQhNQmACkDBbABhAPaFNaSImVQmSPbENaVMaWKHbMJdHIfKHqHGeCFoAFeLEkSEpLDbJCp
WCbFBfHBToXhESuIDdXSkPBkDoQBgXPaFNaSIkPBKqFnGRpBGnQRuBEKhEiXDoXSqFRlISgWRtXIKgWlDIsCQlOGqFRaFNaSInGR
pBGKmIlWOmDCuEDmEDmFDqBCmACkDBpARgXPhAPaSItMDtSCKcMSbDRiMQgMQkFPgNPeIObWOaHNaINdLdOJcSJjTMeBLiCrEJlD
QmNOImDuEDiJCbHRiERaAJaDOIfObTJsGSqTOImEDmFDtMDqBCtSCgXPhAPaSIcLScMScORiMQgMQkFPgNPmMOjFMcVLaWKHlItX
IdXSkPBcJeEInGRpBGdXSkPBKoXdXSkPBKiEdNJnBRqEFKhEiXDqFRiERdNJlIStXIKvGbLCmKSqFRcJSeEInGRpBGKjWjIMuXMh
FQmFDoJDlPCiIQhOQkDBgXPaFNaSIKcLScMScNRcORgMQkFPgNPaHNaKMHcRaOJdNJgWRtXIcQStNCcJgWInGRpBGcQStNCKoXcQ
StNCKgWtXInQRuBEKhEiXDqFRcRSaOJdNJgWRtXIKiUbGBmKSqFRcJSgWInGRpBGKjWePMuXMhFQmFDoJDgPQhNQmACbABhAPaFN
aSIKbPSaURmVQmSPbENaVMuAKHrKbUJdDMdTLgVeAJdDMcTLIaOdOJcSJgWRbVLeBLIkPuXKiIQhOQkEBhQQkIOIjWMePMoJDbAB
oBJhAPaFNaSIaURgMQnUPeIObWObENaVMcULaWKHoXhESuIDdXSkPBkDbABhAPaFNaSIkPBKqFnGRpBGnQRuBEKhEiXDoXSqFRlI
SgWRtXIKiEpPJsCQlOGqFRaBNtWJnGRpBGKdXwPBpRSlXGuEDmEDmFDsMBoXSpARqFRhAPaSItMDKcMSbDRmVQmSPbENuAKHjWeP
MuXMkPKhFQmFDoJDgPQhNQmACkDBbABhAPaFNaSImVQmSPbENaVMaWKHbMJdHIfKHhXGoCGeCFoAFeLEkSEcFDpNDbJCpWCbFBfH
BTsErXGpGGpHGqGNfBEkEBlNBeIObXLaWHpUGeNMwDDeKBaAObULdNJkIOmNOaENdBNdCMdDMbVLeBLaSKrKeAJaVMdPLcRbTJaT
SeIObWOHaBtWJfGNuAKHaAgVJmMOaVMHbTgVJaQJeIObWOaVMHaOgVJaQJbDRaVMHdVSdWRaDOdBNdDMcTLtXKIcScVLaOJaTHiL
RaWHlJSdNJdVSlMSdWRgWReBLaSKIjIjEMlNMkPBmKKbKSiJCdUSaMBiERdNJcJScKRaGMaSKIgKcSJnUPcULdMeAJtWJaKMbXLd
PLuAKHiEdOJcORcVLHfOgKJcMSnUPHcJScKRlEPaGMdTLtXKIvUvKEuOEpDDfCDkHMsSBeIObXLaWHvPNpHGuGEfBEmHDaAObULd
NJqTOaFNaGMcTLaSKIgLcSJgNPcULdMeAJtWJaKMbXLdPLuAKHiCcSJgMQcVLHfOgLJcMSgNPHiEdOJcORcVLHcJScKRrJQlFPaG
MdTLtXKIbMJdGIbIHbSHeRGfSEiBDpVCdEBToDfDCbVLtXIeIOaWHtNCkDoQBaFNaSIkFPuAHtINkPBKgJhLFkIOtXIbXLaWHqEF
KdUjPBpARmKSmLScORaWHKgIlUFgNPbENuAHqEFKmGuMOwKDhJQoTGgREhMQgTEiVDsJDhOQkDBqFRkFPgNPuAHqDEtMDKcRSaOR
gUQiCQgKPgLPaAObTOdQNeONbULeALtWKaJcUHcVHjTMeBLgMqUHlDQmNOIkDkPBmKKkFPqUHiNSuEDlMSdWRmNOIcMbWHsGSqTO
IbABaFNaSIbNSfOSbHRiERgUQiCQgKPgLPpCOeONgVMcSLdNKJcOaWHiJRtNCkDoQBaFNaSIkFPuAHtINkPBKsGdKItXIcORaWHh
BSiAGpBGeDRqEFKdUjPBmKSsGSdKItXIcORaWHKmKhBSiAGpBGeDRqEFKgOjDMeMMwQMhJQoTGlUFhMQgTEuOEkMEgNPbENuAHKb
NSfOSbHRiERiCQgKPgLPdQNeONdLMdMMtWKJwQpBKgOMjDMeMMhJQoTGlOGlUFhMQgTEuOEkMEgXPhAPaFNaSIiCQgKPdQNdLMdM
MdNKJgWtXIjVRuIDkDoQBgXPaSIbENuAHtINkPBKmLaWHeUSqEFKdUjPBmKSgWRtXImLSaWHKmKeUSqEFKhDjDMeMMwQMlOGhKQo
UFhMQgTEuOEkMEkFPgNPbENuAHKaNScPRnSQoBPaBNaQMtWKJoFbXHdDMdTLjFdPHdDMcTLIbDcUHcVHgWRbVLeBLIwQpBKpUGhK
QgJFhQQkIOIhDMjDMeMMmSHlOGuOEkMEhAPaFNaSIcPRpPQpQPaAObTOaBNaQMdOLdNKJoDfDCkIOtXIbXLaWHlSLtNCkDoQBgXP
aSIbENuAHtINkPBKgJhLFbVLtXIeIOaWHrFOqEFKdUjPBpARmKSmLScORaWHKoUlUFkFPbENuAHqEFKmIuMOqCChKQoUFgREhMQg
TEqACtTChOQkDBqFRgXPaSIkFPgNPuAHqDEtSCKcRSaORnSQoBPrEOaBNcSLtWKJwQhDMpBKjDMeMMsDGlOGhKQoUFhMQgTEuOEk
MEhAPaFNaSInSQoBPaBNaQMdNKJdFJdHIbOHeRGfPFjNEiBDbQCnMBTpAjVRuIDjPRkPBiEeAJtWJdWRvMLaSIjPRkPBKmKkLSpB
GfMSuBEKmIuMOqCChJQoTGhKQoUFiDEgTEiNSuEDqACtTCpARmKSgKPdNJiHQtXIqDEtSCKmKfOSeAJtWJvMLaSIkLSpBGKiNjUD
mKSqFRfOSiEReAJtWJdWRvMLaSIKaTSbDRiMQgMQkFPgNPeIObWObXLdPLuAKpBpAKpSRpHGfALsVRrAGfQFiDEdVSdWRaSIcLSc
MScNRcORcVLaWKHpAjPRkPBkNcKIaSIhBSiAGpBGjPRkPBKfQeVFmKSqEFhSRuBEKwOmXPmQPsJDfJNvRDsWNlRClVBdLMdNJiHQ
gXPtXIKbKrICmKSbHRtWJkLSpBGKiNuEDbKSrICmKSbHRtWJKcLScMScNRcORiMQgMQkFPgNPaINaJMaKMuAKHpAiJRtNCdWaSIi
JRtNCKmKfMSuBEKwOmXPmUPsJDfJNvRDtTCeGNlKBgUQgKPdNJdCMtXIKdUaMBmKSdWRaSIkLSpBGKiNuEDdUSaMBmKSdWRaSIKb
PSaURmVQmSPbENaVMuAKHsLfELeKLkPBmKKiNSuEDiJCdUSaMBdWRaSIbPSaURdPLaWKHpAjVRuIDjPRkPBkEeKBvLLtWJmNOaSI
fELkPBKmKkLSpBGfMSuBEKrGuMOrVBhJQoTGmJFgIFhMQuVEiNSuEDrUBlVBpARmKSgUQdNJgXPtXItEFtVBKhAeBIwJPpCJvLLt
WJmNOaSIKaTSbDRmVQmSPqUOcVLuAKHdFJdGIfKHeRGfPFfSEiBDbQCdEBTpAjVRuIDjPRkPBlVlNBiHQaGMaSIkPBKmKkLSpBGf
MSuBEKiNjVDpARmKSlMSiGRtXIKlMlEIsDPkOGmKSaGMaSIkLSpBGKmIlWOmDCuEDiVDqACtTClVBpARiHQhQQaSItMDtSCKaTSb
DRiMQgMQkFPgNPeIObWOaJMaKMdQdOJcSJvTNeBLgLrEJlEPmNOImDvSDcQCbNSfOSaAJaDOIiEbTJdKRqTOIiVDsJDtMDqACtSC
iHQhQQaSIcMScNRcORiMQgMQkFPgNPmMOfGNcVLaWKHiGtXIjPRkPBkNcKIhBSiAGpBGjPRkPBKlHcPJcQScECtNCjPRkPBKfOdN
JfQSeVFqEFhSRuBEKbKkBCmKSqFRcRSiEJdNJiGRtXIKlEsDPkOGkNIaGMaSIkLSpBGKmXmQPnAPwOPsJDfJNpDDsWNlRClVBiHQ
aGMaSIKcLScMScNRcORiMQgMQkFPgNPaINaJMaKMuAKHmXmQPnAPwOPkPKsJDfJNpDDsWNlRClVBlNBiHQaGMaSIiMQgMQgNPaIN
aJMaKMaWKHhPdNJiJRtNClMcKIhBSiAGpBGiJRtNCKpAiJRtNCKlMtXIfMSuBEKiNjVDmKShPRdNJlMStXIKpQsDPkOGlHJaQMtW
JkLSpBGKmXmUPnFPwOPsJDfJNpDDtTCeGNlKBhQQaGMaSIKbPSaURmVQmSPbENaVMuAKHeHbUJdBNdTLbBeAJdBNcTLIcRdOJcSJ
lMSbVLeBLImKdUSkPKaMBcJScKRIlKBnSJhQQaGMaSIbPSaURqOQbENaVMcULaWKHpAjVRuIDjPRkPBlVlKBhQQaGMaSIkPBKmKk
LSpBGfMSuBEKiNjVDpARmKSlMSiGRtXIKfOpQJsDPkOGmKSaQMtWJkLSpBGKoErGOwPBuEDiVDtTCrUBlVBpARhQQaSItMDtVBKa
TSbDRmVQmSPqUOaVMuAKHmXmUPnFPwOPkPKsJDfJNpDDtTClVBeGNlKBhQQaGMaSImVQmSPbENaVMaWKHbRJdJJcIIkGIfKHeRGf
PFfSEiBDbQCdEBTsErXGpGGpHGqGNfBEkEBlNBeIObXLaWHpUGeWMsTCeKBaAObULdNJkIOmNOaENdBNdCMdDMbVLeBLaSKrKeAJ
aVMdPLcRbTJaTSeIObWOHaBtWJfGNuAKHaAgVJmMOaVMHbTgVJaQJeIObWOaVMHaOgVJaQJbDRaVMHdVSdWRaDOdBNdDMcTLtXKI
cScVLaOJaTHiLRaWHlJSdNJdVSlMSdWRgWReBLaSKItNmKKbKSiJCdUSaMBiERdNJcJScKRaSKIgKcSJnUPcULdMeAJtWJaKMbXL
dPLuAKHiEdOJcORcVLHfOgKJcMSnUPHcJScKRlEPaGMdTLtXKIvUvKEuOEpDDfCDkHMsSBeIObXLaWHsANhLFuGEfBEmHDaAObUL
dNJqTOaFNaGMcTLaSKIgLcSJgNPcULdMeAJtWJaKMbXLdPLuAKHiCcSJgMQcVLHfOgLJcMSgNPHiEdOJcORcVLHcJScKRrJQlFPa
GMdTLtXKIbMJdGIbIHbSHeRGfPFfSEiBDbQCdEBTpAiJRtNCjPRkPBgJlUFrCObENuAHqEFfNEgREjPRkPBKgWlDIvAQbABpARaF
NaSIjPRkPBKmKeUSqEFfMSuBEKdUjPBpARmKSmLScORaWHKgIlUFgNPbENuAHqEFKpImJFgIFgREgTEdUSaMBpARmKSqFRgNPuAH
tEFqDEKcRSaORgUQiCQgKPgLPaAObTOdQNeONtWKaJcUHcVHjTMeBLgMqUHlDQmNOIkPmKKiNSuEDjPBlMSdWRgWRIaSIfOSbHRg
UQiCQpCOgVMcSLdNKJcOaWHjPRkPBbPcOHhBSiAGpBGjPRkPBKmJhVFpARbPScOHjPRkPBKsGdKItXIcORaWHfMSuBEKdUjPBmKS
sGSdKItXIcORaWHKmKhBSiAGpBGeDRqEFKgOjDMeMMwQMhJQoTGlUFhMQgTEkMEgNPbENuAHKbNSfOSbHRiERiCQgKPgLPdQNdLM
dMMtWKJwQpBKgOMjDMeMMhJQoTGlOGlUFhMQgTEkMEgXPhAPaFNaSIiCQgKPdQNdLMdMMdNKJgWtXIjPRkPBbPlTHfQSeVFqEFjP
RkPBKrApSGpARbPSlTHjPRkPBKmLaWHfMSuBEKdUjPBmKSgWRtXImLSaWHKmKeUSqEFKhDjDMeMMwQMlOGhKQoUFhMQgTEkMEkFP
gNPbENuAHKaNScPRnSQoBPaBNaQMtWKJoFbXHdDMdTLjFdPHdDMcTLIbDcUHcVHgWRbVLeBLIwQpBKpUGhMQnLElDQkIOmNOIhDM
jDMeMMmSHlOGkMEhAPaFNaSIcPRiCQpQPaAOaBNaQMdOLdNKJpAiJRtNCjPRkPBgJlUFrCObENuAHrFOqEFfNEgREjPRkPBKcOqO
HvAQbABpARbENuAHjPRkPBKmKeUSqEFfMSuBEKdUjPBpARmKSmLScORaWHKoUlUFkFPbENuAHqEFKvFrAGsDGgREgTEdUSaMBpAR
mKSqFRkFPgNPuAHuTGqDEKcRSaORnSQoBPrEOaBNtWKJwQhDMpBKjDMeMMsDGlOGhKQoUFhMQgTEkMEhAPaFNaSInSQoBPaBNaQM
dNKJdFJdHIbOHeRGfPFfSEiBDbQCdEBTfWJfXIgAHrMJrNIrOHgBTkVSoHRqIQqJPqKOqLNqMMsULAbVtXIfDLtNCkIcTInHOnIO
pGGpBGfDLtNCKvNsKFrSFtEFqDEoKMfDLtNCKkItXIqXOnLOuBEKpAqFRdKRtXIKkQeCTfQFmKSvNFtEFqDEKtQEuGEfKTbOTcLS
cMSbDRqUOaVMcVLuAKeLfTEiDEkQTmKSkPKbABbSTbPSbENHbUdNJeKLkPBaAcSJnHOnIOpGGpBGeKLkPBKvNtEFtQEuGEqDElNM
eKLkPBKaAdNJnLOuBEKpAqFRdKRtXIKeLfTEkQTmKSvNEtEFqDEKsKFrSFbSTbPSbDReIObWOaJMaKMbXLdPLuAKHeLnLEoPOkQT
mQPkPKiTBbABlCTgLPrEJmNOaSIbSTkFPgNPmMObENaWKHgRgTEoPPqFRmCOkPKbTOeFBbABlJSoBJhAPaSIbPSaURnUPeIObWOb
ENaWKHeHNhIMfALeMMfVLgUJiHIiMHhCGhJGgHFhKFgSEhMEqACtTCrUBlVBhXhBGrAGfSThRSfNEjPRkPBkFeIHaWHmPPgTPqXO
nLOuBEKlNeKBrQBdDMeBLtXItEFtVBKoPsDPnIOpBGKvDpDDfCDdUSaMBtCMwMLpARmKSwRDrQBtEFtFNqDEtVBKsKFrSFdFTbMT
bNSfOSaORoBPrEOaQMcSLeCfQFmJFfSThRSfNEjPRkPBgIgJFgNPbWOaWHKeCfQFmJFkQTmKSKdJTaNSgKPgLPaAObTOJeThHFfS
TfNEjPRkPBlXmWGqFRgNPaWHsDPpBGKlXmWGvQPqFRgNPaWHKlXmWGqFRgNPqUHsDPnIOpBGKbKpRSeSSiAGlXGlACiJCkJTkEBp
EOoXSpARmKSqFRKtFNqDEdJTcRSbHRiERgKPgLPpCOdNKJeKsPLkDBsDPpBGjVDaXRfELkPBkDeKBvQPwMLfELkPBKbXpGLbOHnH
GeCTgJFkQTbWOdPLaWHnIOpBGKpRnHGjOShRShTEpEOwMLoXSbWOdPLaWHKtLoFMwSHpGLsWNlRCePMnHGbQCfHBbOHbWOeCTeVF
hHFkQTqFRmSHsDPnIOpBGeGNtVBKbDjFHaVHpSRpUGhDMsNObOHqHGeCTeVFhHFkSEtCMpARkQTqFRKtFNqDEoJDbRTaNScPRpQP
aAObTOaBNaQMdOLdNKJfBEtGNvEMeXLtDNsANfALqGNoRNgUJlDIrJIqOHmVHhCGhJGgHFhKFsXEsJDiIBQaJbXHaWHoKMfDLtNC
lNMeKLkPBeCfQFmJFfKTbOTcLScMSkFHeIHmTPgIPrFOgJOqEFKvNtEFtQEuGEqDElNMeKLkPBKpOlRCsTCoQNlNBeKBrQBdDMeB
LtXIaHNaINaWHtEFKeLgREpLTpDDfCDtCMwMLkQTqFRvNEwRDtEFqDEKsKFrSFdFTbMTfOSaORoBPrEOaQMcSLtWKaHaWHtINoQN
kPBeCfQFeRTeSSiAGhVRvNFtQEuGElNMeKLkPBKgTnLEgNPbWOaWHKeCfQFmJFkQTmKSKtEFqDEdJTaNSaORgKPgLPaAObTOaBNd
NKJdPaWHeKLkPBeCfQFmJFdGTdVSgXIkIIgIPgJOqEFKvWuTGtQEuGEqDElNMeKLkPBKwToKCfDCoQNlNBeKBrWCsEBaHNaKMdPL
aWHuTGKeLgREpVToKCfDCtCMwMLkQTqFRvWErWCuTGqDEKsOGpGGdJTaNSaORgKPgLPaAObTOdLMdMMbULeALtWKJaHaWHtINoQN
kPBfTgTEdXSjPBdWRgWRdBIeBIgNPqUHnIOpBGoQNeKLkPBKdXjEBtCMoXScMSbEHwSHtINoQNlNMeKLkPBKfQgIFfTSgTEmKSgN
PaWHKfQgIFfTSgTEmKSgNPqUHnIOpBGKfQpRSiAGlXGeCFoAFkQTqFRKdJTcRSbHRiERgKPgLPpCOaBNgVMcSLJaHaWHtINoQNkP
BeBrSLvNFdBIdDItQEuGEoQNlNMeKLkPBKeCgJFeLTnLEkQTbWOaWHKeLnLEbWOeCTeVFhHFkQTqFRmSHsDPpBGKgWaGIbDRjFHa
VHhDMdHIbOHqHGeCTeVFhHFtCMkQTqFRKsKFtEFqDEbRTcPRpQPaAObTOaBNaQMdOLdNKJaHaWHtINoQNkPBfTgTEdXSjPBdWRgW
RgXPdBIeBIsDPpBGoQNeKLkPBKhEpDDfCDtCMwMLoXSvUDtQEuGElNMeKLkPBKgTnLEgNPbWOaWHKeCfQFmJFkQTmKSKqDEdJTaN
SbHRgKPgLPaAObTOaBNgVMcSLdNKJaHaWHtINoQNkPBeCfSTnLEvNFkIOdBIdDInIOpBGtQEuGEoQNlNMeKLkPBKhEpDDfCDtCMw
MLoXSvUDtQEuGElNMeKLkPBKgTnLEgNPbWOaWHKeCeVFhHFkQTqFRKsKFtEFqDEdJTaNScPRgKPgLPaAObTOaBNaQMdOLdNKJeHN
tGNsANtFNqGNeMMfVLgUJlDIrJIqOHmVHhCGhJGgHFhKFgSEhMEsJDqACtTCrUBlVBQbVtXIfCLuIDeKLkPBaFaSItINoQNkPBKe
RjAGoATeVRqEFKcRiEJdNJdVSdKRtXIKeLfTEiDEkQTmKSlISaSIKbSTaTScNRcORcVLhXiAGlXGiBTcHDuIDiJRtNChXiAGlXGi
BTcHDiSDjWDiJRoKMcACtNCeKLkPBKlFwUItXImPPgTPnLOuBEKbRaOJcPJdNJdGTgWRtXIKeLfNEgREkQTqFRiFTaSIKtQEbITa
URmSPmMOaVMdPLuAKHbVtXIfCLuIDeKLkPBaFaSItINoQNkPBKkItXIqXOnLOuBEKpAqFRdKRtXIKpWbKCkQTmKSvHCiFTlISaSI
qDEtSCKtQEuGEbOTcMSbDRqUOaVMcVLHeLfNEgREkQTqFRkPKbABiFTaFNaSIbITaURaWKHhXiAGlXGiBTcHDuIDiJRtNChXiAGl
XGiBTcHDfJDiJRtNCtINoQNkPBKkItXIqXOnLOuBEKbRaOJcPJdNJdGTgWRtXIKeLfNEgREkQTqFRiFTaSIKuGEbITaURqUOcVLu
AKHhLFvEMeXLfVLpONnSJiHIgMHhCGhJGvJFgSEhMEiVDsJDgPCrUBlVBQbVtXIfDLtNCaFaSItINoQNkPBKkItXIqXOnLOuBEKc
RiEJdNJdVSdKRtXIKeLfTEiDEkQTmKSlISaSIKuGEbSTaTScNRcORqUOcVLaGwVItXIoKMtNCeKLkPBaFaSItINoQNkPBKlFwUIt
XImPPgTPnLOuBEKbRaOJcPJdNJdGTgWRtXIKeLfNEgREkQTqFRiFTaSIKtQEbITaURmSPmMOaVMHbVtXIfDLtNCaFaSItINoQNkP
BKkItXIqXOnLOuBEKpAqFRdKRtXIKpWbKCiKCkQTmKSvHCiFTlISaFNaSIqDEKtQEuGEbOTcMSbDRqUOaVMcVLHeLfNEgREkQTqF
RkPKbABiFTaFNaSIbITaURaWKHbVtXIfDLtNCaFaSItINoQNkPBKkItXIqXOnLOuBEKbRaOJcPJdNJdGTgWRtXIKeLfNEgREkQTq
FRiFTaSIKuGEbITaURqUOcVLHbENsHLhIMfALnSJiHIgMHgHFhKFgSEhMEqACtTCrUBlVBQmNtXIvVOkPBiApBGjVRrLDvVOkPBK
bNaAJvDShESrLDvVOkPBKeBtXIwWLuBEKkDkEBhAPmNOtXIKcDcECbLCdXSkCRbGBqFRwXBiARpBGtSCtVBKdEdXBtKToXSKoKCf
DCfKTbOTcLScMSbDRmSPqUOaVMcVLkDkEBgLPbTOdNJbQcQCiWTiNSjVDiARpBGKbQcQCtKToXSKbSTbPSkFPgNPeIObWOHjPkDB
pARgLPdNJjPkDBgLPrEJiARpBGvVOkPBKjPkDBpARgLPrEJvVOkPBKjPkDBgLPrEJmNOdBIiARrXNpBGKbQcQCdUSjPBtKTpARKb
STaTScNRcORkFPgNPmMObENHbUeKLbMJdETkEBtKTbTOeALdNJkPBkEeKBkIOpHLgWIiARoTGpBGuJPkPBKvNhHFrSFhLFtQEuGE
fBEeKLjARvEMkEBbTOqHGmJFbQTiJCtKTpARoBJeSSoTGuJPkPBKiNcXDdUSkEBvOLmKSbTOeALdNJKsDpHGwOPvOLmWPpBGKiNm
GDdUSkEBbTObMJiBDbQTiJCtKTpARmKSKuOEkMEfJNtMDbITbPSaURnUPeIObWObENaVMcULaWKHvPNeGNkHMvILpPJnSJlDIrJI
iMHtJGpJFpKEhFDhNChOBQuVvKElFPqTOdDIeBImSPqUOaVMcVLdHlMIlCTlJSaOJdWRaSIbSTbPSbDRaWKHgTnLEoBPrEOdMJeA
JkFPgNPeIObWOaJMaKMbXLdPLHfRgREdJTaQJdWRdDMeBIaSIbSTcNRcORjFMcVLaWKHeLfNEgREkQTkPKcPRcSJeBLbABcITdDI
aSIbITaURbENaVMcULaWKHfLoUFfTSgTElFPdDIbPSkFPgNPaVMHrKMvLLbCMvMLpTNiCJhQIiMHhKFgSEhMEhFDrUBlVBQeLfTE
iDEdETdXSsSBbXLbEHeGBeLfTEiDEkQTmKSiFTlISaSIaWKkPKmOTmLSaIHtIBNcRoBJsGSlFIsDPlXGqFRkPKcLSbDRkFPbEHoQ
BNeLfTEiDEkQTmKSiFTlISaSIaWKkPKmOTmLSaIHoQBNvLLaFNvMLiCJhQIiMHhCGhJGgSEhMErUBlVBQkDkEBgNPbWOaWHlFPqT
OaSKiBhEDtKToXSpBKlOGkGTcJSaFNIkDkEBwJPxAOdNJgXPhAPkIOmNOaSKIiBhEDdUSjPBtKTpARpBKlOGkGTsGSdWRgWRaFNI
cOcUHiERcSLbRJbOHiBTjVDtKTpARpBKlOGcITcKRaFNeBLIsANiCJiHIqOHmVHsCGhKFhUDhOBQaQdNJdDMaSKiEdNJdKRaSKIi
JbHRbQCaNJiERaQJkGTlMSdDMIbNdNJsGSaSKIiEdNJcKRaSKIeBIvLLaCJbSTaTScNRcORaKMcVLcSdNJeBLaSKaOdNJgWRaSKI
lOpBGtKKbQTiJCaBNtWJdHTcKRtXKIdFdNJcITaSKIdDIrKMxBJbITaURaVMdPLuAKHaAdNJkEOkPBdDeBIaSItRMxCLpBGKhAmN
IaSIkDPkEOkPBKbUdNJxCLpBGxDLqEFKpAqFRaORdNJKdUcCBvOLmKSlISaSIeGNtVBKaTSbDRmSPqUOaVMcVLHaAdNJkEOkPBdD
eBIaSItRMxCLpBGKhAmNIaSIkDPkEOkPBKbUdNJxCLpBGxDLqEFKpAqFRaORdNJKiBjVDjPRePBpARtLMiFTaSIeGNtVBKfKTbOT
bDRmSPqUOaVMcVLHcDcECbLCiUSjPRkPBfQeVFhHFqEFjOShSRuBEKjPePBpARtLMeGNtVBKdDeBIaSItRMxCLpBGKaTScNRcORa
VMcVLHlOpBGtKKaBNiBTmHDkXJxBJiFTkIOaSIbOTeIObWOdPLaWKHbJiJCnMTaXRkPBeCeDFqEFjNTfNRuBEKmAoDCgKPaAOdNJ
KdDeBIaSItRMxCLpBGKdUcCBvOLmKSlISaSIeGNtVBKbITbPSaURmSPqUOaVMcVLHsSBbCMvMLoFMsHLqGNfJNsPLsWNsLLgUJhQ
IgMHsCGpJFsXEhUDhNCiIBQkDkEBgKPaAOaBJkDkEBhAPmNOdBINmSPqUOkDkEBgXPkIObTaQJaDOdDMIgLcSJlEPeBLIkFPgNPe
IObWOjFMcULHkDkEBgXPkIOaFIkDkEBgLPbTOeOJNkFPgNPeIObWOaINHaNbHJhESmFDdISjPRkDBgLPrEJmNOaSIcNRcORkFPgN
PmMOaWKHaQkOMpBGtKKdJJoCGiBThEDkJTeFBlJSoBJiFThAPaSIbOTbPSnUPaVMaWKHkDkEBgXPkIOaOdMJeAJdWRjTMcTLIiEe
AJcKRdTLIbDRkFPgNPeIObWOaJMaKMbXLdPLHdLdOJcSJjTMeBLbTaQJaDOdDMIdMdOJcSJaGMeBLIiEdOJdKReBLIkDkEBgXPkI
OIcNRcORkFPgNPeIObWOjFMcVLHrKbUJdDMdTLrKeAJdDMcTLIgLcSJlEPeBLIaOdOJcSJgWRbVLeBLIkDkEBgXPkIOIaURkFPgN
PeIObWOaVMcULHkRNgUJiHIiMHsCGhUDhOBQmNtXIvVOkPBdEdXBdFTbNSgKJaAJuJPvVOkPBKeBtXIwWLuBEKkDkEBhAPmNOtXI
KePcCBtLMvOLtRMxCLpBGKdEdXBtKToXSKfKTbOTcLScMSmSPqUOaVMcVLdQdNJlUNqEFkDkEBgLPbTOdNJKbQcQCkJTaLSaXBkB
RwBCpDDfCDtRMxCLpBGKbQcQCtKToXSKtMDtSCbSTbPSbDRkFPgNPeIObWObENaWKHdEdXBdGTdHTdVSlMSgXIkIIkDPkEOkPBdC
bVItXIuRMxDLqEFKkDkEBgLPbTOdNJKjIcACtLMvOLtRMxCLpBGKbQcQCtKToXSKlNBeKBbSTbPSkFPgNPeIObWOaJMaKMbXLdPL
HdQdNJlUNqEFjPkDBpARgLPdNJKfQeVFhHFsAFdXSkDBdWRgXPdBIeBIlONxCLpBGKjPkDBpARgLPrEJvVOkPBKbQcQCdUSjPBtK
TpARKbSTaTScNRcORkFPgNPmMObENcVLHdQdNJlUNqEFiBmHDdETkEBtKTbTOdNJKeKeBLkEBkIOdBIdDIlONtRMxCLpBGkPBKmH
bTOiBDbQTiJCtKTpARoBJuJPkPBKePcCBtLMvOLtRMxCLpBGKjHhHFhESjVReCFoAFiBDbQTiJCtKToXSpARKbITbPSaURnUPeIO
bWObENaVMcULHdQdNJlUNqEFkDkEBgLPbTOdNJKcQmACdISkDBgXPdBIeBIlONxCLpBGKbQcQCtKToXSKbSTbPSkFPgNPeIObWOb
ENcVLHdQdNJlUNqEFkDkEBgLPbTOdNJKbQoDCbFTkEBkIOdBIdDIlONtRMpBGKbQiJCtKTpARKbSTaURkFPgNPeIObWObENaVMHf
JNsWNeWMsLLeGNpPJnSJlDIrJIiMHsCGpJFpKEhUDhNChOBQkDkEBgNPbWOaWHlFPqTOaSKiBhEDtKToXSpBKlOGkGTcJSaFNIkD
kEBwJPxAOdNJgXPhAPkIOmNOaSKIiBhEDdUSjPBtKTpARpBKlOGkGTsGSdWRgWRaFNIvQtGNkOGnCPhIMhXGoCGjGFiBTjVDtKTp
ARpBKgNPcVHlOGlUFcITcKRlEPaFNaGMeBLIaBNvLLiCJiHIqOHmVHsCGpJFhUDhOBQkAhLFdLMbULaBJsAFkKpHGeCToAFhLFdE
TaMBpARbULpBKdFTaORaBJtGGtDFNmFpDDmAPoKCePMvUDvHCtQEuGEfBEaMBvQPpARdLMbULpBKaORgKPaBJlOGuOEkMENiBhED
iFTlISaSItKToXSdNKpBKlCTlJSeOJlOGNeHNbCMvMLbENoFMsHLgUJhQIgMHsCGpKEhUDhNChOBQrMJrNIrOHkUTkVSoHRkWQqJ
PqKOqLNqMMsULAcPaBJdLJgWRdBNdCMaGIaJMlBIeEIsQHlTHdETjPRoQNjEMlNMaFwVIbENwSHbULbRJkNIjXHnMTdETdXStINo
QNeKLBjViJRcFDcGDbJCcDCnMTdETiUSdXSjPRBfUfOSaOJcPJmLScOHeCFoAFhHFbQTiJCwNlJSiEJlISgWIhXGoCGlXGiBTjVD
RpGrSLoCGlXGoAFhHFiBTjVDbQTiJCRsOsKMoCGjAGoAFeDFiBTjVDbQTiJCRvWGvNFkOGkAFuOEtQEkTEuGEfBEjPRoQNjEMlNM
fELeKLBpJgIFtTQuQPiKCdQNlGNpIFaOJhHFpKEgTEnLEcECkCRjPRlVQsMPkEOeGNBfOaTSbDHjHSfLSeVFhHFiJRbRJdJJbOHo
AFbQCnSoLJrJQqQIkFPbMJbSHTpRiAGjHSfLSeVFhHFjOShRSgREjVRiJRqHGoAFiBDbQCTlMdKIcMSbDHjOShRSgREjVRiJRdHI
bOHiBDbQCTlBIsQHeLEkSEdETbGRlVQkDPBgUgKJrJQqQIgXPkFPlBIeEIsQHlTHdETjPRlVQkDPBpJgIFtTQuQPiKCdQNlGNpIF
aOJhHFpKEgTEnLEcECkCRjPRlVQkDPkEOeGNBtKToXSpARdNJtXIaWHuTGtEFqDEuIDtNCkPBrRsKFrSFiKNoKMfDLmACoDCvNFs
DPnIOkOGpHGkAFhLFuOEtQEkTEuGEfBEnAPlWOoQNjEMlNMfELeKLdPrSLvNFqUHnIOlOGkOGmJFhHFlUFkAFuOEtQEkTEuGEfBE
iUSdXSkCRjPRrGOtINoQNjEMlNMeKLBlDaDIqTItJQiRQrCOlEIlFIoCGsCQsDPnIOlOGpHGfTEiDEgTEnMTdETdXSsMPtINoQNf
ELeKLBuSdPHpHLpJQfVLpIFrAGoTGpUGoAFmJFfNEpKEgTEnLEkMEnMTdETiUSdXSjPRrUQkDPkEOoQNBdBdDIeBIuLNtRMpHLtF
NqGNfVLlXGsFGpUGfTEiDEkTEdXSkCRjPRlVQkEOlNMBpJgIFgJFiCQoBJrEJgXPdBIeBIxEOwSHuLNxCLtFNqGNpIFsFGoTGeLE
kSEpKEnLEfBEdETlVQkDPrGOeKLBpJgIFgJFuWQuQPlRCsTCkIOdBIdDIuLNtRMxCLtFNqGNjDMeMMpIFoTGpUGfTEiDEfNEgREp
KEgTEdXSjPRlVQkDPkEOePMcCLBpJgIFgJFuWQuQPxFOlRCsTCtRMxCLpIFoTGpUGpKEgTEnLElVQkDPkEOePMcCLBaSIaWHpBGt
EFqDEtNCkPBKaOaQJcSJgWRaGIeBLaJMkNIeEIsQHlTHdETdXSjPRjEMlNMeKLkGlEIbSTkFPaHHgLPeOJlFIaFNnEPvUDbRJlBI
kNIjXHuOEtQEkTEuGEfBEcFDvSDnMTdETdISsMPtINoQNlNMeKLBkGlEIlFIbSTkFPgNPaHHgLPeOJaFNbRJlBIkNIjXHnMTdETd
XStINoQNBuSxGHpJQpTNpIFwKDoAFmJFpKEgTEnLEcGDuEDnMTdETiUSdXSaXRrUQkDPkEOoQNBrApGGfLSfCLmLScOHlXGoAFhH
FvSDbQTmRSiJCaGaJMgWIaUHRaKsKMbIHcOHoAFeDFbQTiJCRvWGvNFvUDlTHpHGkAFuOEtQEkTEuGEfBEuEDfHTdUSaXRoQNjEM
lNMfELeKLBhUmFDmHDxHPuMOiCQoBJrEJkIOiMQuPPtAHeNMwKDkNIeEIjXHpKEgTEnLEvSDcHDdISkCRjPRlVQsMPkEOlNMBmNq
UOdPHsPLlSLkGIpNDbQCqQkFPdHIbSHTuCpQJoBJgXPhAPiJRdJJdHIbQCTcQnFCgXPaTSbDHiJRdHIbOHbQCTwKDlBIsQHpKEgT
EnLEtHDbFTdUSbGRlVQkDPrGOcBLBbRnTJoLJdHToNQqQIkFPlBIsQHlTHdETjPRlVQkDPBpJgIFtTQuQPoECkIOpIFkNIeEIhHF
pKEgTEnLEcECdXSkCRjPRlVQkDPkEOBlMkIImNOaTSbDHeIOjHSfLSeVFhHFiJRkGIbOHoAFbQCqQkFPdHIbSHTlMwUIaTSbDHeI
OjHSfLSeVFhHFiJRbOHoAFbQCTuCaAJbTOeIOiJRdFJbOHbQCTlBIsQHdETbGRkDPkEOBtKToXSpARtWJaSIaWHuTGtEFqDEtMDt
NCkPBKgKaAJnDPrCOsDPnIOkOGpHGgIPgJOkAFhLFeLEkSEgREdETjPRjEMlNMfELeKLgKaAJnDPsDPnIOlOGkOGgIPgJOlUFkAF
eLEkSEnLEdETrGOtINoQNjEMlNMBiRgUQgKJsCQsDPlOGpHGpJQgIPlUFhLFfTEgTEdXSsMPtINoQNfELeKLBqOnUHmSHmMHqUHv
JQiRQnDPrCOoAFpJQgIPgJOkAFhLFeLEkSEfTEiDEnMTdETdXSjEMlNMfELeKLBaIaKHdPHuUNkAMhLLeMMfVLoAFmJFoUFuFFfN
EkMEnMTdETiUSdXSjPRkDPkEOoQNBaArCOgUJsCQnIOkOGpHGpJQgJOkAFhLFfNEgREpKEjPRrUQjEMlNMfELeKLBmDiVDmEDmFD
mGDmHDqACqBCmACmICoDCsCQsDPnIOkOGpHGpJQgIPgJOkAFhLFjEMlNMfELeKLBaIaKHdPHuUNuRMhLLtFNqGNfVLhHFwLFuFFf
TEiDEkTEdXSkCRjPRlVQkEOlNMBgXdBIeBIkFPgNPaIHdPHuLNxCLuUNxDLtFNqGNsFGoTGwLFoUFeLEkSEfBEdETlVQkDPeKLBk
IdBIdDIeIObWOaIHaKHuLNtRMuUNuRMtFNqGNjDMeMMoTGpUGoUFuFFfTEiDEfNEgREdXSjPRkDPkEOBwBoJDpDDfCDiKCoKCfDC
uLNtRMxCLuUNuRMxDLoTGpUGoUFuFFkDPkEOBdNJaSIuAHpBGqEFtMDtSCkPBKaFbENlBIeEIsQHlTHdETjPRtINoQNaFbENlBIk
NIsQHjXHdETdXStINoQNBuSpJQpIFsQHlTHoAFmJFpKEgTEnLEnMTdETiUSdXSjPRrUQkDPkEOBnTgVJaQJlDQaGIaVMaOJcOHoJ
cWDxILxAOaBNdMJaGMoWOiEJgWIeVFhHFjVDRaGaVMgWIcOHRrCOvNFvUDeEIfNEgREpKEuOEuGEfBEjPRrUQfFNjEMlNMfELeKL
BeOgVJaQJaFNaGIaVMcOHoJcWDpENxILxAOaBNdMJmNOaGMoWOiEJgWIeVFhHFjVDRvNFvUDeEIuOEtQEkTEuGEfBEjPRtINoQNj
EMlNMfELeKLBkIeIObWOkNIeEIjXHlTHdXSjPRkEOBrAsCGbNSgLJcJSlDQgXIkFPgNPbRJdJJbOHoCGbPkFHmJSpJFaNSiCQpQJ
oBJgXPhAPbMJdHIoAFTgXkFPgNPdHIbOHTvFGpIFlBIsQHpKEgTEnLEdETlVQkDPrGOBrAsCGbNSgLJcJSlDQgXIkFPgNPbRJdJJ
bOHoCGbPkFHmJSpJFaNSiCQpQJoBJgXPhAPbMJdHIoAFTgXkFPgNPdHIbOHTvFGpIFlBIsQHpKEgTEnLEdETlVQkDPkEOBtKToXS
pARdNJaSIuAHuTGtEFqDEtMDkPBKgUgKJiHQhQQgXPlFIkFPkGIcKIbSHaUHeLTfNRpKQmPPgTPdUkCBsGSgWIaTScOHnGRnBRcI
IbIHhXGeCFgUoBJiHQlFIiMQkFPdJJfKHTiJsWCwONgXPnBRmXPfJNdGIeCFiBDpVCTeGNwPDsJDdEBrUBrGBkEBeKBkGIoCGoAF
eLTsXQpKQmPPgTPnLOuGLEgUiHQhQQqTIeIOdFJcIIbIHoBxJJkIOkFPbRJdJJcIIfKHTaAkIOeIObRJcIIbIHToLrEJgXPeIObM
JdGIbIHTkGIeLTpKQmPPgTPqXOnLOEiHlFIiMQmSHsDPlOGgIPlUFgUQdQNaOJcJIbPHiAGeVFfTSgRRsXQpKQqSPqGNEoPsDPnI
OlOGgIPgJOlUFdQNaOJiAGeVFgRRgTPnLOqGNEbUcVLbHJbOHbDHeTTeVFiBiNDfOSaOJcPJlMSdKIkKTiAGjUDRbQbKClJSiEJc
MSbDHeTTeVFkBCRcKIaUHlXGhHFjNTfSTfNRfBLEiAeVRhXGhBGeCFfQFkSTiDSfNREaEcTIaHNaINcVHbULbRJcJIbPHkSTfTSk
MNfBLEhXhBGiAGeCTfQFeVFeLTiDSgRREiEaPJaQJdKRaRNdSIdCMaJMkGIcKIbSHaUHeLTfNRkMNkTMEkQTmKSqFRdNJtXIaWHp
BGqEFuBEtMDKcIsGIdKIbITaTSbDRbKkBCcRSiEJiGRkGIbQCpRiAGhRSgREiERlISbMJdHIqHGkSETbRJcIIbITcMScNRcORHbM
aNJkSTjOEbMaNJkSThRESiFlMIpVTbKCSfNEgREiJCcRJfKTbOTaTSaURHiBiNDfOScPJiFTcKIkKwNGbMTiEJlISgWIRlXGuEDa
OJdKIbOTcMSbDRHiBiNDbRTcRJlMScKIkKwNGlJSiEJdHTgWIRlXGuEDaOJdKIbSTbPSbDRHdHcJIoATjHFdHcJIoATfLFSlCfOJ
nMTdUBSeVFhHFjPBsGIbSTaTScNRcORHiNjVDhPRlMSdJJkGIfUhHFfOSaOJgWRdHIeCFoAFTtHDbRJcIIbITbPSaURHtKToXSpA
RkQTmKSqFRdNJtXIaWHKaNuCJeOJaFNrASiARtJGlDQlEIlFIaDIqTIiRQnDPrCOsCQsDPnIOkOGpHGeLEkSEgREdETdXSjPRtIN
oQNjEMlNMfELeKLlDtJQiRQdHIaDIqTIhXTrAGlXGsCQnIOlOGkOGeLEnLEdETiUSdXSkCRjPRrGOtINoQNjEMlNMBlDaDIqTItJ
QiRQrCOlEIlFIoCGsCQsDPnIOlOGpHGfTEiDEgTEnMTdETdXSsMPtINoQNfELeKLBlDlEIlFIaDIqTItJQiRQnDPrCOoCGsCQsDP
nIOkOGpHGeLEkSEfTEiDEnMTdETdXSjEMlNMfELeKLBdBdDIeBIrXNlOGkOMpHLsANeMMfVLpIFoCGrAGoTGpUGoAFmJFfNEpKEg
TEnLEkMEnMTdETiUSdXSjPRrUQkDPkEOoQNBfKqOHqRHtJQmWGkSTwKEdGTdHTlEPaDIqTInPPrCOiVDmEDmFDmGDmHDlDIrJImV
HsCQsDPnIOkOGpHGfNEgREpKEjPRrUQjEMlNMfELeKLBiJjICiERaAJkIOmNOaGMgWIiARnHOvSjVDfCDdWRaDIqTIeBImLSiLRe
IObWOcVHpGLGrRrSFfJNcWLgXkIIdBImSPbWHbEHoWOrRFfINDiRqAQeLErICdGTdWIcHRDrRrSFfJNcXLDhHFiBDlAChXTjARtJ
QmWPnHOGcOaVHlXRsOMGaGaVMgWIcOHlXRGmDCiVDmEDmFDmGDmHDmACvNFvUDsCQsDPnIOkOGpHGhLFfNEgREuOEuGEfBEfHTdU
SaXRnAPtINoQNjEMlNMfELeKLBdBdDIeBIuLNtRMpHLtFNqGNfVLlXGsFGpUGfTEiDEkTEdXSkCRjPRlVQkEOlNMBkOpHGfDLwBC
dDMoJDpDDfCDlACnFCkGTgXPdBIeBIuLNtRMxCLtFNqGNeMMsFGoTGeLEkSEfBEbFTlVQkDPeKLBjXcNHcOReIHcJScKRkIOmNOd
BIdDIuLNtRMtFNqGNjDMeMMoTGpUGfTEiDEfNEgREdXSjPRkDPkEOBtHjVDiVDsJDmOTiMHiARsCQbOkFHoCTsDPGcJcKIaDIqTI
cMScOReIHrASlXRnIOGoEbTOaBJaFNrHCrICkXJdHIhXThBSiARlONGpJgJFhUQrLOrHoECiNSrLODfNfVEfDLdWRrHCdGIcFTiN
SDoAFjVDrICeRTiARpHLGgXkFPgNPdHIbOHoCTGoEbTOaBJaFNrHCrICkXJdHIhXTrASlXRlONGwBCoJDpDDfCDuLNtRMxCLpIFw
KDoTGpUGeLEkSEpKEnLEbFTdUSbGRlVQkDPkEOBtWJaSIuAHpBGtEFqDEtMDtSCkPBKaFbENlBIeEIsQHlTHdETjPRtINoQNaFbE
NlBIkNIsQHjXHdETdXStINoQNBuSpJQpIFsQHlTHoAFmJFpKEgTEnLEnMTdETiUSdXSjPRrUQkDPkEOBnTgVJlDQaGIaVMaOJcPJ
cOHdBeBIfJNcWLtHDpWTlPChWCjICaGMkRNgWIaUHjVDRaGaVMgWIcOHRvUDeEIlTHuOEtQEkTEuGEfBEfHTjPRrUQfFNjEMlNMf
ELeKLBeOgVJaFNaGIaVMaOJcPJcOHgLaBJlEPaFIkFPgNPbENaVHaGMiEJgWIRaGaVMgWIcOHReEIlTHjPRtINoQNjEMlNMBkIeI
ObWOkNIeEIjXHlTHdXSjPRkEOBnTlDQgXIkFPgNPbRJdJJbOHgWlDIaURkFHhHRpJFhUQmHDgXPhAPbWOdHIbSHoAFiBDTgXkFPg
NPdHIbOHTpIFlBIsQHpKEgTEnLEdETlVQkDPrGOBnTlDQgXIkFPgNPbRJdJJbOHaNbHJbPSaURkFHmJShHRpJFtTQnFCgXPhAPbM
JdHIoAFTgXkFPgNPdHIbOHTpIFlBIsQHpKEgTEnLElACbFTlVQkDPkEOBtKToXSpARtWJaSIuAHtEFqDEtMDkPBKaAkIOmNOlHJu
CJkNIeEIhBSiARnHOnIOgKgXPkFPbMJdHIfKHiEpPJcKRgXIcORgNHiQQuFFgKPgLPeIObMJbIHeCFTbPnUHmSHcQSqACaNSpPQg
KJgXPhAPdHIbOHbQCTmDCiVDmEDmFDmGDmHDkXJlBIhXTtJQsCQmWPsDPqVOGgKgXPkFPbMJdHIfKHdXrUBcJSgXIcLSgNHpKQnD
EgKPgLPcMSbMJbIHbSHdEBTbPnUHmSHcQSqACaNSpPQgKJgXPhAPdHIbOHbQCTmDCwPBkSEiVDmEDmFDmGDmHDkXJlBIhXTsCQmW
PsDPnIOGaAkIOmNOlHJuCJkNIeEIhBSlXRnHOnIOGaQaGMiEJgWIlDaGIgMQjFHaVHaQMiMQiEJbDHRmVaKHpPQaQJaGMgWIcOHR
uCJeEIiARsCQkOMGaAkIOeIOlHJuCJkNIeEIbIHoCTrASiARnHOnIOGaBaFNkXJlHJlBIkNIoCThBSlONGaBaFNbMJdHIbITaTHb
DHhXTrASlXRlONGaBaFNkXJuCJlBIeEIhXTiARlONGaFaGIaINjFHaVHaQMiEJdUoQBaNSaBNaQJaGMgWImLScOHkCBRwABoJDpD
DfCDuCJeEIiARlONkOMpHLGkQTmKSqFRtWJaSIaWHpBGtMDtSCtVBKeOdMJeAJaRNbCMvMLcIIsGIdKIbITaTSbDRaHNaINaJMaK
MbXLdPLgRpKEjVRiVDqCEmDDgUQiHQhQQmFDqACmICoDChOQnAPmCOlWOdJJkGIkSEbQCdEBgTnLEqCEnOPoWOqACmICoDChOQmC
OlWOfPFfSEbQCdEBTmImCOqCCpKEnLEqBCmACkDBgXPiQQoWOdHIeCFkSEpWCTeVFhHFtHDjPBbRJcIIbITcNRcORiMQgMQkFPgN
PmMOHgRpKEjVRiVDqCEmDDgUQiHQhQQmFDqACmICoDChOQnAPlWOdJJkGIkSEbQCdEBgTnLEqCEnOPoWOqACmICoDChOQlWOfPFf
SEbQCdEBTmIlWOqCCpKEnLEqBCmACkDBgXPiQQoWOdHIeCFkSEpWCTeVFhHFtHDjPBbRJcIIbITcNRcORiMQgMQkFPgNPeIObWOH
jAhHReRGjHFkSTjOEjAhHReRGfLFkSThRESiXkCRpNDhEDpVTbKCdUBSrAGeCFoAFfNEgREiJCdEBfKTbOTaTSaURHiDuGEfBEhE
SfCDvHEwBDcSLiKCfDCeGNvILcPJgREiJCjPBuOtQEkTEvHEtDNhIMiKCfDCeGNvILeDFhSEiJCjPBRvHuOEuGEfBEiKCoKCeGNl
KBaGMtDNfALgWIeVFgREbLCRfQFmJFuEDdXBaOJcLScMSbDRfGNaVMcVLHxKuGEfBEoQBeKBcTLsWNcKIgREiJCjPBoQeKBrQBrR
FsKFkAFtFNeMMsWNsLLeDFhSEiJCjPBRsWgQCoKMoQNlNBxLCrQBaGMrRFrSFhLFtFNfVLgWIhHFfNEbLCbGBRfTEiDEcQCdKIbP
SbDRfGNaJMaKMbXLdPLHxKuGEfBEoQBeKBcTLsWNcKIgREiJCjPBoQeKBrQBrRFsKFkAFqGNeMMsWNsLLeDFhSEiJCjPBRsWgQCo
KMoQNlNBxLCrQBaGMrRFrSFhLFqGNfVLgWIhHFfNEbLCbGBRfTEiDEcQCdKIbPSbDRaHNaINaJMaKMbXLdPLHjAgRReRGoATjHFj
OEjAgRReRGoATfLFhRESiXkBRpNDhEDbKCnMTdUBSrAGeVFhHFeLEkSEbQCjPBbSTaTScNRcORHxMpKErUBrGBkEBiHQhQQmBOoE
OkGIkSEbQCdEBrUrGBkEBrVBgIFgJFnPPrCOhNQmBOoEOfPFfSEbQCdEBTjHhHFiUSkCRsMBkDBrVBhAPpJFgJFiRQrCOdHIeCFo
AFeLEfHBTfNEgREiJCcIIbITbPSaURmVQmSPmMOHpPpQJpCJhQQhAPmNObRJcRJaOJcIIsGIdKIbITaTSbDRmVQmSPqUOHuOuGEf
BEoJNfCDvHEwBDcSLiKCfDCeGNvILcPJgREiJCjPBuOtQEkTEvHEsANhIMiKCfDCeGNvILeDFhSEiJCjPBRvHuOEuGEfBEiKCoKC
eGNlKBaGMsANfALgWIeVFgREbLCRfQFmJFuEDdXBaOJcLScMSbDRbENaVMcVLHxMpKErUBrGBkEBiHQhQQoEOkGIkSEbQCdEBrUr
GBkEBrVBgIFgJFnPPrCOhNQoEOfPFfSEbQCdEBTjHhHFiUSkCRsMBkDBrVBhAPpJFgJFiRQrCOdHIeCFoAFeLEfHBTfNEgREiJCc
IIbITbPSaURmVQmSPqUOHtKToXSpARkQTmKSqFRtWJaSIaWHtEFqDEtMDtSCtVBKxNiCQgKPgLPrEJuSQeIOcPJsQHlTHeCTeVRp
JQgIPrFOgJOeElEIlFIkFPgNPnGRkGIbOHhXGbWnHOnIOpHGfVLbSHhXGjNETgKkFPgNPdFJbOHTmQeGBxNPxONgUQoBJkFPsCQl
OGqGNfJNbOHeLEiBDnMBTsWNqCEmDDkSEbQCqACmICoDCfDCdJJsQHoCGeCTpJQmTPgIPqWOsANrSLFeElEIlFIkFPgNPnGRkGIb
OHhXGkNcKIhBSlXRpHGfVLkGIhXGjNETgKkFPgNPdFJbOHTrGeGBxONgUQoBJaAOkFPbENsCQlOGqGNfJNbRJbOHeLEiBDnMBTqC
EmDDxPBkSEqACqBCmACmICoDCdJJoCGeCTeDRpJQmTPgIPrFOgJOsANfALFxNgUQiCQgKPgLPrEJeIOaNJcPJjXHlTHfQShHRpJQ
gIPrFOgJOFdDaVMlBIcKIcOHkKTiAGhBsFGiRQfOSaOJiAGsVERdLaVMbHJcOHRaBaFNbMJaOJlBIgWIkKTiAGRvHEiKCoKCfDCc
PJlXGjGTfPTjHSeVRgHQrRNkAMhLLFbHaAJeIObWOiARjXHlTHhXGhBGoATmJSeVRrFOgJOFhBiAGbNSiERdQJbENsQHjXHhXGoA
TfQShVRlUNFdLaGMcTIdPLdJJcPJdKIjXHlTHeCTmJShHRkAMrSLFiUlNBeKBwXBdLMcJSdBIcTIbENdPLiKCoKCfDCdJJcPJsQH
lTHeCTfQSeVRlUNkAMhLLFdDaVMlBIcKIcOHkKTiAGhBsFGiRQfOSaOJiAGsVERdLaVMbHJcOHRaBaFNbMJaOJlBIgWIkKTiAGRv
HEiKCoKCfDCcPJlXGjGTfPTjHSeVRhKQlUNkAMhLLFdLaGMcTIdPLdJJcPJdKIjXHlTHeCTmJShHRkAMhLLFkQTmKSqFRdNJaSIu
AHpBGqEFqDEtMDtSCtVBKlDlEIaDIgMQgNPbWOcIIsGIdKIbIHaTHbDHbRTcRSaORgUQiCQgKPgLPaAObTOxQpJFgJFqACtTCiMQ
gMQoVObSHhXGoAFpVCpJgJFuNFjMQoVOmEDmGDmHDnFPmBOoEOhXGoAFcFDpNDbJCTbPcNHmJShHRgIFuNFgNPiVDmGDmHDhNQmB
OoEObOHjGFiBDbQCTgIgJFuNFnWPoVOiVDmGDmHDhNQmBOoEOeRGfPFiBDbQCTbIHiAGlXGiJCbRTbNSbHRiERgUQiCQgKPgLPbT
OJgRkBReLEkSEjOEpLTiNDbKCaUlXRbSHcMHpRGoATjHFSaUlXRbSHcMHeSGoATfLFShXGoCGeVFhHFjVDbQCdFTbMTcRScPRJwB
oJDfCDsWNfDCcVLaUHjUDkBCrRrSFhLFwRFtGNeXLoJDpDDsWNeWMiAGhHFiXDcECRtGkOGrRNrSFhLFfDLwRFwBCaVMoJDfCDsW
NsLLcOHhHFjVDiJCRrRsKFkAFwRFtGNvEMoJDfCDsWNsLLjAGeDFjVDiJCRbDHhBGrAGcQCbNSfOSaORbBNaQMcSLJfCwGDcTLrX
GpGGpHGtDNfALcKIlXGeVFjUDiKoKCrWCrXGpGGpHGtDNfALfJNeNMlXGeVFcHDbLCRrWrXGsOGkOGtDNkAFiKCfDCaVMfJNsPLc
OHpSGjVDiJCRiKfDCrWCrXGsOGkOGtDNhIMfJNsPLjAGeDFjVDiJCRdKIfQFmJFhEDaNSaORbBNdLMdMMbULeALJiKfDCoRNsSBr
WCcTLrXGpGGpHGsANfALcKIlXGeVFkBCiKoKCrWCrXGpGGpHGsANfALfJNeNMlXGeVFcHDbLCRrWrXGsOGkOGsANkAFiKCfDCaVM
fJNsPLcOHpSGjVDiJCRiKfDCrWCrXGsOGkOGsANhIMfJNsPLjAGeDFjVDiJCRdKIfQFmJFhEDaMBaNSaORdQNeONdLMdMMbULeAL
JgRjUReLEkSEjOEiNDpVTbKCaUhHRbSHcMHoCTpRGjHFSaUhHRbSHcMHoCTeSGfLFSiAGlXGeCFoAFiBDiJCdJTcRSbHRiERJuKx
RDiHQhQQsCGnIGiQQoWOkGIoCGeCFpLDqBmICoDCsBCsCGnIGiQQoWOnEPoSOrLOoCGeCFcFDbJCpWCTnIoWOsBGsDGoUFqACmIC
oDCkFPhUQoSOrLObOHqHGiBDbQCTqAmICoDCsBCsDGnIGnOPoWOhUQoSOrLOeRGfPFiBDbQCTcIIeVFhHFjVDbRTcPRnSQoBPpCO
JdBdDIeBIkRNoFMsHLbIHaTHbDHbRTcRSaORaBNaQMcSLJwBoJDfCDfDCoRNsSBcVLaUHjUDkBCrRrSFhLFwRFvPNeXLoJDpDDsW
NeWMiAGhHFiXDcECRvPkOGrRNrSFhLFfDLwRFwBCaVMoJDfCDsWNsLLcOHhHFjVDiJCRrRsKFkAFwRFvPNvEMoJDfCDsWNsLLjAG
eDFjVDiJCRbDHhBGrAGcQCaMBbNSfOSaORaBNaQMcSLJuKxRDiHQhQQsCGnIGiQQoWOkGIoCGeCFpLDqBmICoDCsBCsCGnIGiQQo
WOnEPrLOoCGeCFcFDbJCpWCTnIoWOsBGsDGoUFqACmICoDCkFPhUQrLObOHqHGiBDbQCTqAmICoDCsBCsDGnIGnOPoWOhUQrLOeR
GfPFiBDbQCTcIIeVFhHFjVDbRTcPRnSQoBPrEOJtKToXSpARkQTmKSqFRdNJaSIuAHuTGtEFtMDtSCKaAkIOmNOlHJuCJkNIeEIh
BSiARnHOnIOgKgXPhAPbMJdHIiQuFFmNOgMQkGIbIHbSHeCFTcNqOHiRQvKEkBRiJRqACcPRpPQgKJbTOkFPgNPdJJbOHeLEbQCT
mDCiVDmEDmFDmGDmHDkXJlBIhXTtJQsCQmWPsDPqVOGgKgXPhAPbMJdHIhHgHFiJRqACgMQbIHbSHeCFpVCTbPcNHcQSkBRiJRqA
CaNScPRpPQgKJkFPgNPbOHbQCTuNFmDCoAFiVDmEDmFDmGDmHDmACkXJhXTtJQsCQmWPsDPnIOGaAkIOmNOlHJuCJkNIeEIhBSlX
RnHOnIOGaQaGMiEJgWIaQaGMeBIcVLiEJbDHaUHRiMdPHpKQfVLwKEkSEmEDnAPkEBdJTpPQgKPgLPaQJaVMoEOcOHfNEiJCbGBR
rLOwBCgREjVDiVDsJDoJDfCDuCJeEIeRTiARhCQrXNkOMpHLGaAkIOmNOlHJuCJkNIeEIrASiARnHOnIOGaBaFNkXJlHJlBIkNIo
CThBSlONGaBaFNkXJuCJlBIeEIhXTlXRlONGaBaFNkXJuCJlBIeEIhXTiARlONGaQaGMiEJgWIaQaGMeBIcVLiEJbDHaUHRpVbKC
fHTdUSoQBdJTaNSaBNaQJaVMcOHiJCkCBRwABoJDpDDfCDuCJeEIiARlONkOMpHLGkQTmKSqFRtWJaSIuAHpBGtEFtMDtSCtVBKu
OtQEkTEuGEfBEvHEtDNgOMhIMfALiKCoKCfDCeGNePMvILfQFmJFeVFhHFdXBjPBcLScMScNRcORfGNjFMcVLgRpKEjVRiVDqCEm
DDgUQiHQhQQmFDqACmICoDChOQnAPmCOlWOdJJkGIkSEbQCdEBgTnLEqCEnOPoWOqACmICoDChOQmCOlWOfPFfSEbQCdEBTmImCO
qCCpKEnLEqBCmACkDBgXPiQQoWOdHIeCFkSEpWCTeVFhHFtHDjPBbRJcIIbITcNRcORiMQgMQkFPgNPmMOHjAhHReRGjHFkSTjOE
jAhHReRGfLFkSThRESiXkCRpNDhEDpVTbKCdUBSrAGeCFoAFfNEgREiJCdEBfKTbOTaTSaURHpKgTEnLEqCEiQQnCPoWOqACqBCm
ACmICoDChOQmQPnAPmCOlWOeCFoAFfQFmJFdEBdXBfKTbOTcLScMSiMQgMQgNPbWOHiDuGEfBEhESfCDvHEwBDcSLiKCfDCeGNvI
LcPJgREiJCjPBuOtQEkTEvHEtDNhIMiKCfDCeGNvILeDFhSEiJCjPBRvHuOEuGEfBEiKCoKCeGNlKBaGMtDNfALgWIeVFgREbLCR
fQFmJFuEDdXBaOJcLScMSbDRfGNaVMcVLHuNvNFvUDgIFrSFhLFuGEfBEmEDfCDgKPgLPcTLmHDsLLlWOcPJcKIhHFgREiJCjPBs
RoSOmEDjWMfCDgXPhAPcTLjIMsLLmCOlWOcKIiJCjPBRwXfDCiUBeKBjHShKFpKQuGLvNhKFrSFpKQhTLEpIoAFeRTrAGfLSpJFe
JFhMQuGLEmJiUSxMBvNFxKBrSFhTLEhLFfVLpSGeVFhHFfNEgREkBCkCBRoAfHTiIBpIFpJFpKEqAQtHiNDkJTiUSrUBePBxPBgP
QoKMCiNhFDiUSlNBuXQwXBgPQjIMCjWMwDDcALhHFjVDcECbLCaXBbGBRlVBsJDhNQkSEiDEuEDbQCcQCaOJdKIbSTbPSbDRqOQk
FPgNPbWOjFMcULHjAgRReRGoATjHFjOEjAgRReRGoATfLFhRESiXkBRpNDhEDbKCnMTdUBSrAGeVFhHFeLEkSEbQCjPBbSTaTScN
RcORHtQuGEfBEvHEgOMfALoKCfDCePMvILfQFeVFhHFeLEkSEbQCdXBjPBbSTcLScMScNRcORjFMcVLHwOmXPiVDfJNpDDiHQhQQ
aGMhNQmUPnFPeGNkGIpNDbQCdEBnXeGBxNPxONhQQcTIpKQuGLjAhHRvNFrAGfLShKFrSFpKQhTLEpIpJFeJFhMQuGLEhHkCRxMB
vNFxKBrSFhTLEhAPfJNdHIqHGoAFkSEiBDnMBToSpDDmCOcCBsROvUDbCMwVIuGEfDLiNuEDiUSjRRmQBeKBwXBqBPcALCcHjWDc
XDkCRjPRsMBxSMrTLxPBmUPcALCrLOkDBhAPsJDhNQnFPePMdHIiBDbJCpWCbFBfHBTsSBhLFfVLwDDsLLfTEiDEfNEgREtHDcQC
iJCcIIbITbPSaURqOQnUPeIObWObENaVMcULHhHbHRbBJaBJjHFhESfJDnXkEBwOPgLPbTObBJaBJNkGdTIwMLvOLbMTaBJdBINn
XkEBgLPkIOwOPbMJlMIkKTkLStGGNaOgVJdOJgWRdDMdTIwMLvOLeOJdBINeGNsSBpHGsANhLFfVLwDDsLLeCFoAFfTEfNEgREcQ
CiJCdEBfKTbOTbPSaURgNPeIObWObENaVMcULHuNvNFvUDgIFrSFhLFuGEfBEmEDfCDgKPgLPcTLmHDlWOcPJcKIhHFgREjPBsRo
SOmEDjWMfCDgXPhAPcTLjIMmCOlWOcKIiJCjPBRdTfCLwADdBIoJDiIBeHNxBJqAQfDLjHhKFpKQiUSrUBqCExPBgPQCiIwXBqAQ
ClNBaGMiEJgWIeVFhHFkBCbGBRoAfHTiIBpIFpJFpKEqAQjHhKFpKQiUSrUBqCExPBgPQCeVFhHFaXBbGBRlVBsJDhNQkSEiDEuE
DbQCcQCaOJdKIbSTbPSbDRqOQkFPgNPbWObENaJMaKMbXLdPLHtIePBaQMaFNuDNsRMiEJlMIkLSnGRoVGeRhJGoATjHFdUSiIBu
MQoOQiCQaAJOgLoMPbRJdHTlDIuMQoOQrEJaDIqTIOoAjHFdFTbTJlMSkIIOoAfUFdFTfOSbTJOmCOpUGoWOlVBsFGwLFiRQhNQe
VFhHFeLEfTEiDEbQCcQCjPBbSTbPScNRcORqOQkFPgNPeIObWObENjFMHtHiNDuEDkJTdUSjRRiIBcCBwKDvUDpKEuGEqAQfDLpN
vSDiXDnMTaLSbGRrUBcCBmDDxPBvUDuGEgPQfDLCpNvSDiXDfHTaLSkCRiIBeKBwKDwBDwXBpKEqAQcALCjHhKFeJFpKQuGLiUSr
UBeKBqCExPBvHEwXBgPQcALClVBhNQkSEfNEgREbQCiJCbSTbPSaURqOQcULHcXcCLvOLwKDxMBpKEiVDfJNpDDrUBiHQhQQaGMm
FDnFPeGNkGIkSEbQCdEBwOmXPiVDfJNpDDhQQaGMmUPnFPeGNkGIpNDbQCdEBTbHpPJhQQdDIhHRvNFrKMxBJrSFuGEfDLjHeJFu
GLiUSeKBvHEwXBcALCbMJeCFoAFfHBTsSBhLFfVLsLLfTEiDEfNEgREtHDcQCiJCcIIbITbPSaURmVQmSPbENaVMcULHtKToXSpA
RkQTmKSqFRtWJaSIuAHtEFqDEtMDtSCtVBKfWJfXIgAHrMJrNIrOHkUTkVSoHRqIQqJPqKOqLNqMMsULAxTJxUIxVHxWGxXFyAEy
BDyCCyDByETyFSyGRyHQyIPyJOyKNyLMyMLyNKyOA"
      for c in trace.toUTF8 do
        let k := c.toNat
        if k ≤ 32 then continue
        if pending != 0 then
          let i := (pending-97)*24 + (k-65)
          if k < 65 || k ≥ 89 || i ≥ vars.size then throwError "bad index"
          stk := stk.push vars[i]!
          pending := 0
        else if k ≥ 97 then
          pending := k
        else
          if stk.size < 2 || k < 65 || k ≥ 85 then throwError "bad step"
          let y := stk.back!
          let x := stk[stk.size-2]!
          stk := stk.pop.pop.push (Lean.mkApp3 op.toExpr (Lean.mkNatLit (k-65)) x y)
      if pending != 0 || stk.size != 1 then throwError "incomplete proof"
      Lean.Elab.Tactic.closeMainGoal `resolution stk.back!


set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
private lemma exclusion (hf : ∀ i, f i < 168) (u : Labels X Y f 0) (v' : Labels Y X f 10)
    (h : Ordered5 X Y) (k : Ordered5 Y X) : False := by
  have e : (certificate hf u v' h k).val = 0 := by
    simp (config := {maxSteps := 4000000}) only [certificate,merge,cmpFact,crossFact,extraFact,passFact,orderFact]
    decide +kernel
  have h₁ := (certificate hf u v' h k).property
  rw [e] at h₁
  exact Holds.empty h₁

private lemma high_ge (he : p ∈ floorSet H b a) (q : ZMod 7) :
    gap H a b q ≤ gap H a b p := by
  have e := floor_mem.mp he q
  unfold gap at e ⊢
  linarith

private lemma sorted_axes (o : Pairs5 H a A b B) (z : Pairs5 Hᵀ i I j J)
    (e : gap Hᵀ j i b ≤ gap Hᵀ j i a) : False := by
  obtain ⟨h₁,h₂,_⟩ := z.order o.toTwoPairs.flip e
  have e' : gap H b a j ≤ gap H b a i := by
    simp only [gap,wt_transpose] at e ⊢
    linarith
  obtain ⟨h₃,h₄,_⟩ := o.order z.toTwoPairs.flip e'
  obtain ⟨R,ra,rb,r1,r2⟩ := axis_exists o (gap Hᵀ i j)
  obtain ⟨C,ci,cj,c1,c2⟩ := axis_exists z (gap H a b)
  have rc : Ordered5 R C := by
    simp only [Ordered5,diff,ra,rb,ci,cj]
    exact ⟨floor_mem.mp h₁ _,c1,c2,high_ge h₂ _⟩
  have cr : Ordered5 C R := by
    simp only [Ordered5,diff,ra,rb,ci,cj]
    exact ⟨floor_mem.mp h₃ _,r1,r2,high_ge h₄ _⟩
  obtain ⟨f,hf,u,v'⟩ := labels_exist R C
  exact exclusion hf u v' rc cr

private lemma no_five_five (h : CHad H) (hr : ∀ a, (layer H a).card ≤ 2)
    (hc : ∀ a, (layer Hᵀ a).card ≤ 2) (hr5 : countLayers H = 5)
    (hc5 : countLayers Hᵀ = 5) : False := by
  obtain ⟨a,A,b,B,o⟩ := pairs_five h hr hr5
  obtain ⟨i,I,j,J,z⟩ := pairs_five h.transpose hc hc5
  rcases le_total (gap Hᵀ j i b) (gap Hᵀ j i a) with e|e
  · exact sorted_axes o z e
  exact sorted_axes o.flip z e

end Quint

namespace Six
section Real
private def Rep (x y z w t : ℝ) : Prop :=
  (0 < x → x ≤ y ∨ x ≤ z ∨ x ≤ w ∨ x ≤ t) ∧
  (0 < y → y ≤ x ∨ y ≤ z ∨ y ≤ w ∨ y ≤ t) ∧
  (0 < z → z ≤ x ∨ z ≤ y ∨ z ≤ w ∨ z ≤ t) ∧
  (0 < w → w ≤ x ∨ w ≤ y ∨ w ≤ z ∨ w ≤ t) ∧
  (0 < t → t ≤ x ∨ t ≤ y ∨ t ≤ z ∨ t ≤ w) ∧
  (x < 0 → y ≤ x ∨ z ≤ x ∨ w ≤ x ∨ t ≤ x) ∧
  (y < 0 → x ≤ y ∨ z ≤ y ∨ w ≤ y ∨ t ≤ y) ∧
  (z < 0 → x ≤ z ∨ y ≤ z ∨ w ≤ z ∨ t ≤ z) ∧
  (w < 0 → x ≤ w ∨ y ≤ w ∨ z ≤ w ∨ t ≤ w) ∧
  (t < 0 → x ≤ t ∨ y ≤ t ∨ z ≤ t ∨ w ≤ t)

private def Fork (x y z w t : ℝ) : Prop :=
  Rep x y z w t ∧ (0 < x ∨ 0 < y ∨ 0 < z ∨ 0 < w ∨ 0 < t) ∧
  (x < 0 ∨ y < 0 ∨ z < 0 ∨ w < 0 ∨ t < 0)

private def Duo (x y z w t : ℝ) : Prop :=
  x = y ∧ ((0 < x ∧ z < x ∧ w < x ∧ t < x) ∨
    (x < 0 ∧ x < z ∧ x < w ∧ x < t))

variable {x y z w t a b c : ℝ}
private def Twice (x y z w t : ℝ) : Prop :=
  (x ≤ y ∨ x ≤ z ∨ x ≤ w ∨ x ≤ t) ∧
  (y ≤ x ∨ y ≤ z ∨ y ≤ w ∨ y ≤ t) ∧
  (z ≤ x ∨ z ≤ y ∨ z ≤ w ∨ z ≤ t) ∧
  (w ≤ x ∨ w ≤ y ∨ w ≤ z ∨ w ≤ t) ∧
  (t ≤ x ∨ t ≤ y ∨ t ≤ z ∨ t ≤ w) ∧
  (y ≤ x ∨ z ≤ x ∨ w ≤ x ∨ t ≤ x) ∧
  (x ≤ y ∨ z ≤ y ∨ w ≤ y ∨ t ≤ y) ∧
  (x ≤ z ∨ y ≤ z ∨ w ≤ z ∨ t ≤ z) ∧
  (x ≤ w ∨ y ≤ w ∨ z ≤ w ∨ t ≤ w) ∧
  (x ≤ t ∨ y ≤ t ∨ z ≤ t ∨ w ≤ t)


private lemma twice_of_fork (h : Fork x y z w t) : Twice x y z w t := by
  unfold Fork Rep at h
  unfold Twice
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> grind only

set_option maxHeartbeats 500000 in
private lemma split_aux (h1 : b < c) (h2 : c < a)
    (f : Twice x y z w t) (g : Twice (x-a) (y-a) (z-b) (w-b) (t-c))
    (h : y < x) : False := by
  unfold Twice at f g
  by_cases h3 : x ≤ z
  · grind only
  by_cases h4 : x ≤ w
  · grind only
  grind only

private lemma Twice.swap (f : Twice x y z w t) : Twice y x z w t := by
  unfold Twice at *
  grind only

private lemma Twice.neg (f : Twice x y z w t) : Twice (-z) (-w) (-x) (-y) (-t) := by
  unfold Twice at *
  simp only [neg_le_neg_iff]
  grind only

private lemma split_eq (h1 : b < c) (h2 : c < a)
    (f : Twice x y z w t) (g : Twice (x-a) (y-a) (z-b) (w-b) (t-c)) :
    x = y := le_antisymm (le_of_not_gt (split_aux h1 h2 f g))
      (le_of_not_gt (split_aux h1 h2 f.swap g.swap))


private lemma balance (f : Fork x x z z t) :
    (0 < x ∧ z < 0 ∧ z ≤ t ∧ t ≤ x) ∨ (x < 0 ∧ 0 < z ∧ x ≤ t ∧ t ≤ z) := by
  unfold Fork Rep at f
  grind only

set_option maxHeartbeats 1000000 in
private lemma both (ha : 0 < a) (hb : b < 0) (h1 : b < c) (h2 : c < a)
    (f : Fork x y z w t) (g : Fork (x-a) (y-a) (z-b) (w-b) (t-c))
    (p : Duo x y z w t → ¬ Duo (x-a) (y-a) (z-b) (w-b) (t-c))
    (q : Duo z w x y t → ¬ Duo (z-b) (w-b) (x-a) (y-a) (t-c)) :
    x = y ∧ z = w ∧ 0 < x ∧ x < a ∧ b < z ∧ z < 0 ∧
    ((t = x ∧ t-c = z-b) ∨ (t = z ∧ t-c = x-a)) := by
  have u := twice_of_fork f
  have v := twice_of_fork g
  have hxy := split_eq h1 h2 u v
  have hzw : -z = -w := split_eq (neg_lt_neg h2) (neg_lt_neg h1) u.neg (by
    simpa only [neg_sub_neg,neg_sub] using v.neg)
  have e := neg_injective hzw
  subst y w
  have r := balance f
  have s := balance g
  clear u v f g
  unfold Duo at p q
  grind only


private def Binary (x y z w t : ℝ) : Prop :=
  ∃ d e, 0 < d ∧ e < 0 ∧ (x = d ∨ x = e) ∧ (y = d ∨ y = e) ∧
    (z = d ∨ z = e) ∧ (w = d ∨ w = e) ∧ (t = d ∨ t = e)

private lemma bin_bad (ha : 0 < a) (hb : b < 0)
    (f : Binary x y z w t) (g : Binary (x-a) (y-a) (z-b) (w-b) (t-a))
    (f' : Fork x y z w t) (g' : Fork (x-a) (y-a) (z-b) (w-b) (t-a))
    (q : Duo z w x y t → ¬ Duo (z-b) (w-b) (x-a) (y-a) (t-a)) : False := by
  obtain ⟨d,e,hd,he,hx,hy,hz,hw,ht⟩ := f
  obtain ⟨l,m,hl,hm,hx',hy',hz',hw',ht'⟩ := g
  have hh : x = y ∧ y = t ∧ z = w := by
    have u := twice_of_fork f'
    have v := twice_of_fork g'
    clear q f' g'
    unfold Twice at u v
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> rcases ht with rfl|rfl <;> grind only
  obtain ⟨rfl,rfl,rfl⟩ := hh
  have u := balance f'
  have v := balance g'
  clear * - u v q
  unfold Duo at q
  grind only



private lemma high_tail (ha : 0 < a) (hb : b < 0) (hbc : b < c)
    (hx : 0 ≤ x) (hy : y ≤ x)
    (hs : x < z ∨ x < w ∨ x < t)
    (f : Rep x y z w t) (g : Rep (x-a) (y-a) (z-b) (w-b) (t-c))
    (h : Duo z w x y t → ¬ Duo (z-b) (w-b) (x-a) (y-a) (t-c)) :
    z = w ∧ w = t ∧ x < t := by
  have ht : t ≤ z ∨ t ≤ w := by
    have hu := f.2.2.2.2.1
    grind only
  have h₁ := g.2.2.1
  have h₂ := g.2.2.2.1
  clear g f
  unfold Duo at h
  grind only

private lemma flat_start (ha : 0 < a) (hb : b < 0) (hbc : b < c) (hca : c < a)
    (h : 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ w ∧ 0 ≤ t)
    (f : Rep 0 y z w t) (g : Rep (0-a) (y-a) (z-b) (w-b) (t-c))
    (hu : Duo z w 0 y t → ¬ Duo (z-b) (w-b) (0-a) (y-a) (t-c)) :
    y = 0 ∧ z = w ∧ w = t := by
  have e : y = 0 := by
    have := g.2.2.2.2.2.1
    grind only
  subst y
  by_cases ht : 0 < z ∨ 0 < w ∨ 0 < t
  · obtain ⟨hz,hw,-⟩ := high_tail ha hb hbc le_rfl le_rfl ht f g hu
    exact ⟨rfl,hz,hw⟩
  grind only

private lemma split_tail {d : ℝ} (ha : 0 < a) (hb : b < 0) (hbc : b < c)
    (hd : 0 < d) (hy : 0 ≤ y) (hx : y < x)
    (f : Rep x y z w t) (g : Rep (x-a) (y-a) (z-b) (w-b) (t-c))
    (hv : Rep (x-0) (y-0) (z-d) (w-d) (t-d))
    (hu : Duo z w x y t → ¬ Duo (z-b) (w-b) (x-a) (y-a) (t-c)) :
    z = w ∧ w = t ∧ x < t :=
  high_tail ha hb hbc (hy.trans hx.le) hx.le (by have := hv.1; grind only) f g hu

private lemma split_end {u v : ℝ} (hbc : b < c) (hca : c < a)
    (hx : x < u) (hy : y < u) (hxy : x ≠ y)
    (hz : z < v) (hw : w < v) (hzw : z ≠ w)
    (h : Rep (x-(a+v)) (y-(a+v)) (u-(b+z)) (u-(b+w)) (u-(c+v))) : False := by
  have h1 := h.2.2.1
  have h2 := h.2.2.2.1
  have h3 := h.2.2.2.2.2.1
  have h4 := h.2.2.2.2.2.2.1
  clear h
  grind only



end Real

private structure Base (H : Matrix (ZMod 7) (ZMod 7) ℂ) (a A : ZMod 7) : Prop where
  mat : CHad H
  pair : a ≠ A
  eq : layer H a = {a,A}
  single : ∀ x ∉ layer H a, ∀ y, wt H x = wt H y → x = y
  small : ∀ p, (layer Hᵀ p).card ≤ 2

private structure Frame (H : Matrix (ZMod 7) (ZMod 7) ℂ) (a A i j k l m : ZMod 7) : Prop where
  base : Base H a A
  cov : ∀ t, t ∉ layer H a ↔ t = i ∨ t = j ∨ t = k ∨ t = l ∨ t = m
  ij : i ≠ j
  ik : i ≠ k
  il : i ≠ l
  im : i ≠ m
  jk : j ≠ k
  jl : j ≠ l
  jm : j ≠ m
  kl : k ≠ l
  km : k ≠ m
  lm : l ≠ m

variable {l t s w : ZMod 7}
private lemma Base.row (b : Base H a A) : wt H A = wt H a :=
  (mem_layer _ _).mp (by rw [b.eq]; simp)

private lemma Base.card (b : Base H a A) : (layer H a)ᶜ.card = 5 := by
  rw [card_compl,b.eq,card_eq_two.mpr ⟨a,A,b.pair,rfl⟩,ZMod.card]

private lemma Frame.swap (o : Frame H a A i j k l m) : Frame H a A j i k l m :=
  ⟨o.base,fun t => by have h := o.cov t; grind only,
    o.ij.symm,o.jk,o.jl,o.jm,o.ik,o.il,o.im,o.kl,o.km,o.lm⟩
private lemma Frame.flip (o : Frame H a A i j k l m) : Frame H a A k l i j m :=
  ⟨o.base,fun t => by have h := o.cov t; grind only,
    o.kl,o.ik.symm,o.jk.symm,o.km,o.il.symm,o.jl.symm,o.lm,o.ij,o.im,o.jm⟩
private lemma Frame.rotate (o : Frame H a A i j k l m) : Frame H a A m j k l i :=
  ⟨o.base,fun t => by have h := o.cov t; grind only,
    o.jm.symm,o.km.symm,o.lm.symm,o.im.symm,o.jk,o.jl,o.ij.symm,o.kl,o.ik.symm,o.il.symm⟩

private lemma Frame.out (o : Frame H a A i j k l m) : i ∉ layer H a :=
  (o.cov i).mpr (.inl rfl)

private lemma Frame.ne (o : Frame H a A i j k l m) : wt H i ≠ wt H j :=
  fun e => o.ij (o.base.single i o.out j e)

private lemma Frame.cover (o : Frame H a A i j k l m) (x : ZMod 7) :
    x = a ∨ x = A ∨ x = i ∨ x = j ∨ x = k ∨ x = l ∨ x = m := by
  have h := o.cov x
  simp only [o.base.eq,mem_insert,mem_singleton] at h
  tauto

private lemma change_zero (he : wt H i = wt H a) (p q) : change7 H a i p q = 0 := by
  simp [change7,gap,he]

private lemma Frame.exists_ge (o : Frame H a A i j k l m) (p q r)
    (h : 0 < change7 H a r p q) :
    (r ≠ i ∧ change7 H a r p q ≤ change7 H a i p q) ∨
    (r ≠ j ∧ change7 H a r p q ≤ change7 H a j p q) ∨
    (r ≠ k ∧ change7 H a r p q ≤ change7 H a k p q) ∨
    (r ≠ l ∧ change7 H a r p q ≤ change7 H a l p q) ∨
    (r ≠ m ∧ change7 H a r p q ≤ change7 H a m p q) := by
  obtain ⟨x,hx,he⟩ := wt_extreme o.base.mat a r p q
  change change7 H a r p q ≤ change7 H a x p q at he
  have hh : x ∉ layer H a := fun e => (h.trans_le he).ne (change_zero ((mem_layer _ _).mp e) p q).symm
  have hv := (o.cov x).mp hh
  grind only

set_option maxHeartbeats 600000 in
private lemma Frame.rep (o : Frame H a A i j k l m) (p q) :
    Rep (change7 H a i p q) (change7 H a j p q) (change7 H a k p q)
      (change7 H a l p q) (change7 H a m p q) := by
  unfold Rep
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro h
    have he := o.exists_ge p q i h
    grind only
  · intro h
    have he := o.exists_ge p q j h
    grind only
  · intro h
    have he := o.exists_ge p q k h
    grind only
  · intro h
    have he := o.exists_ge p q l h
    grind only
  · intro h
    have he := o.exists_ge p q m h
    grind only
  · intro h
    have hx : 0 < change7 H a i q p := by rw [change_rev H a _ p q]; exact neg_pos.mpr h
    have he := o.exists_ge q p i hx
    simp only [change_rev H a _ p q,neg_le_neg_iff] at he
    grind only
  · intro h
    have hx : 0 < change7 H a j q p := by rw [change_rev H a _ p q]; exact neg_pos.mpr h
    have he := o.exists_ge q p j hx
    simp only [change_rev H a _ p q,neg_le_neg_iff] at he
    grind only
  · intro h
    have hx : 0 < change7 H a k q p := by rw [change_rev H a _ p q]; exact neg_pos.mpr h
    have he := o.exists_ge q p k hx
    simp only [change_rev H a _ p q,neg_le_neg_iff] at he
    grind only
  · intro h
    have hx : 0 < change7 H a l q p := by rw [change_rev H a _ p q]; exact neg_pos.mpr h
    have he := o.exists_ge q p l hx
    simp only [change_rev H a _ p q,neg_le_neg_iff] at he
    grind only
  · intro h
    have hx : 0 < change7 H a m q p := by rw [change_rev H a _ p q]; exact neg_pos.mpr h
    have he := o.exists_ge q p m hx
    simp only [change_rev H a _ p q,neg_le_neg_iff] at he
    grind only



private def Below (H : Matrix (ZMod 7) (ZMod 7) ℂ) (a p q : ZMod 7) :=
  ∀ i, gap H i a p ≤ gap H i a q

private def MinCol (H : Matrix (ZMod 7) (ZMod 7) ℂ) (a p : ZMod 7) :=
  ∀ q, Below H a q p → Below H a p q

private def Across (H : Matrix (ZMod 7) (ZMod 7) ℂ) (a p q : ZMod 7) :=
  ¬ Below H a p q ∧ ¬ Below H a q p

private lemma Below.trans {x y z} (hx : Below H a x y) (hy : Below H a y z) :
    Below H a x z := fun i => (hx i).trans (hy i)

private lemma Below.eq (h : CHad H) (hp : Below H a p q) (hq : Below H a q p) :
    wt Hᵀ p = wt Hᵀ q := by
  funext x
  have h₁ := le_antisymm (hp x) (hq x)
  have h₂ := le_antisymm (hp 0) (hq 0)
  have hz : wt H 0 p = wt H 0 q := by simp [wt,h.row0]
  simp only [gap,wt_transpose] at h₁ h₂ ⊢
  linarith

private lemma min_col_exists (a s : ZMod 7) (H : Matrix (ZMod 7) (ZMod 7) ℂ) :
    ∃ p, MinCol H a p ∧ Below H a p s := by
  classical
  let S := univ.filter fun p => Below H a p s
  have hs : s ∈ S := mem_filter.mpr ⟨mem_univ _,fun _ => le_rfl⟩
  obtain ⟨p,hp,hm⟩ := exists_min_image S (fun p => ∑ i, gap H i a p) ⟨s,hs⟩
  have hle := (mem_filter.mp hp).2
  refine ⟨p,?_,hle⟩
  intro q hq i
  by_contra! hi
  exact (hm q (mem_filter.mpr ⟨mem_univ _,hq.trans hle⟩)).not_gt
    (sum_lt_sum (fun i _ => hq i) ⟨i,mem_univ _,hi⟩)

private lemma change_pair (h : CHad H) (e : ¬ Below H a p q) :
    ∃ i j, i ≠ j ∧ 0 < change7 H a i p q ∧ change7 H a j p q = change7 H a i p q ∧
      ∀ t, change7 H a t p q ≤ change7 H a i p q := by
  unfold Below at e
  push Not at e
  obtain ⟨x,hx⟩ := e
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => change7 H a i p q) univ_nonempty
  obtain ⟨j,hj,hij⟩ := wt_extreme h a i p q
  exact ⟨i,j,hj.symm,(sub_pos.mpr hx).trans_le (hi x (mem_univ _)),
    le_antisymm (hi j (mem_univ _)) hij,fun t => hi t (mem_univ _)⟩

private structure Ends (H : Matrix (ZMod 7) (ZMod 7) ℂ) (a A i j k l m p q : ZMod 7)
    : Prop extends Frame H a A i j k l m where
  lowP : MinCol H a p
  lowQ : MinCol H a q
  pos : 0 < change7 H a i p q
  neg : change7 H a k p q < 0
  fst : change7 H a j p q = change7 H a i p q
  snd : change7 H a l p q = change7 H a k p q
  lo : change7 H a k p q ≤ change7 H a m p q
  hi : change7 H a m p q ≤ change7 H a i p q

set_option maxHeartbeats 700000 in
private lemma Base.ends (b : Base H a A) (hp : MinCol H a p) (hq : MinCol H a q)
    (he : Across H a p q) : ∃ i j k l m, Ends H a A i j k l m p q := by
  obtain ⟨i,j,ij,hi,hj,hub⟩ := change_pair b.mat he.1
  obtain ⟨k,l,kl,hk,hl,hlb⟩ := change_pair b.mat he.2
  simp only [change_rev H a _ p q,neg_pos,neg_inj,neg_le_neg_iff] at hk hl hlb
  have h₂ : change7 H a j p q ≠ 0 := by rw [hj]; exact hi.ne'
  have h₄ : change7 H a l p q ≠ 0 := by rw [hl]; exact hk.ne
  have ik : i ≠ k := by grind only
  have il : i ≠ l := by grind only
  have jk : j ≠ k := by grind only
  have jl : j ≠ l := by grind only
  let D : Finset (ZMod 7) := {i,j,k,l}
  have hsub : D ⊆ (layer H a)ᶜ := by
    have aux (x) (hx : change7 H a x p q ≠ 0) : x ∈ (layer H a)ᶜ :=
      mem_compl.mpr fun h => hx (change_zero ((mem_layer _ _).mp h) _ _)
    simp only [D,insert_subset_iff,singleton_subset_iff]
    exact ⟨aux i hi.ne',aux j h₂,aux k hk.ne,aux l h₄⟩
  have hr : ((layer H a)ᶜ \ D).card = 1 := by
    rw [card_sdiff_of_subset hsub,b.card,card_eq_four.mpr ⟨i,j,k,l,ij,ik,il,jk,jl,kl,rfl⟩]
  obtain ⟨m,hm⟩ := card_eq_one.mp hr
  have hne : m ∉ D := (mem_sdiff.mp (show m ∈ (layer H a)ᶜ \ D by rw [hm]; simp)).2
  simp only [D,mem_insert,mem_singleton,not_or] at hne
  refine ⟨i,j,k,l,m,⟨⟨b,?_,ij,ik,il,Ne.symm hne.1,jk,jl,Ne.symm hne.2.1,kl,
    Ne.symm hne.2.2.1,Ne.symm hne.2.2.2⟩,hp,hq,hi,hk,hj,hl,hlb m,hub m⟩⟩
  intro t
  rw [← mem_compl,← sdiff_union_of_subset hsub,hm]
  simp only [D,mem_union,mem_insert,mem_singleton]
  grind only



private lemma Frame.fork (o : Frame H a A i j k l m) (h : Across H a p q) :
    Fork (change7 H a i p q) (change7 H a j p q) (change7 H a k p q)
      (change7 H a l p q) (change7 H a m p q) := by
  obtain ⟨x,_,_,hx,_⟩ := change_pair o.base.mat h.1
  obtain ⟨y,_,_,hy,_⟩ := change_pair o.base.mat h.2
  rw [change_rev H a _ p q,neg_pos] at hy
  have hu := (o.cov x).mp (fun e => hx.ne' (change_zero ((mem_layer _ _).mp e) _ _))
  have hv := (o.cov y).mp (fun e => hy.ne (change_zero ((mem_layer _ _).mp e) _ _))
  exact ⟨o.rep p q,by grind only,by grind only⟩

private lemma floor_peak {S : Finset (ZMod 7)} (hs : S.Nonempty)
    (e : ∀ t ∈ S, change7 H a t p q = change7 H a i p q)
    (lt : ∀ t ∉ S, change7 H a t p q < change7 H a i p q) :
    floorSet Hᵀ q p = S := by
  have f (u v) : gap Hᵀ q p u ≤ gap Hᵀ q p v ↔ change7 H a v p q ≤ change7 H a u p q := by
    simp only [change7,gap,wt_transpose]
    constructor <;> intro h <;> linarith
  ext x
  rw [floor_mem]
  constructor
  · intro h
    by_contra hx
    obtain ⟨y,hy⟩ := hs
    exact (lt x hx).not_ge ((e y hy).symm.trans_le ((f _ _).mp (h y)))
  intro hx y
  rw [f,e x hx]
  by_cases hy : y ∈ S
  · exact (e y hy).le
  exact (lt y hy).le

private lemma Frame.peak (o : Frame H a A i j k l m)
    (hi : 0 < change7 H a i p q) (hj : change7 H a j p q = change7 H a i p q)
    (hk : change7 H a k p q < change7 H a i p q)
    (hl : change7 H a l p q < change7 H a i p q)
    (hm : change7 H a m p q < change7 H a i p q) :
    floorSet Hᵀ q p = {i,j} := by
  apply floor_peak (a:=a) (i:=i) (by simp)
  · simp [hj]
  intro x hx
  simp only [mem_insert,mem_singleton,not_or] at hx
  by_cases e : x ∈ layer H a
  · rw [change_zero ((mem_layer _ _).mp e)]
    exact hi
  have he := (o.cov _).mp e
  grind only

private lemma pair_neg (h : CHad H) (hij : i ≠ j) (hs : floorSet Hᵀ q p = {i,j}) :
    code7 H i j q = -code7 H i j p := by
  have hne : q ≠ p := by
    rintro rfl
    have e : floorSet Hᵀ q q = univ := by ext; simp [floor_mem,gap]
    have hh := congrArg Finset.card hs
    rw [e,card_univ,ZMod.card,card_eq_two.mpr ⟨i,j,hij,rfl⟩] at hh
    contradiction
  have hx := low_sum7 h.transpose q p hne
  rw [hs,sum_pair hij] at hx
  have hc : code7 H i j q / code7 H i j p = _ := cross_codes h.transpose p q i j
  rw [div_eq_iff (cnz7 h _ _ _)] at hc
  have hv : code7 Hᵀ p q j / code7 Hᵀ p q i = -1 := by
    rw [div_eq_iff (cnz7 h.transpose _ _ _)]
    linear_combination hx
  simpa [hv] using hc

private lemma Frame.opposed (o : Frame H a A i j k l m)
    (h : Duo (change7 H a i p q) (change7 H a j p q) (change7 H a k p q)
      (change7 H a l p q) (change7 H a m p q)) :
    code7 H i j q = -code7 H i j p := by
  rcases h with ⟨e,⟨hi,hk,hl,hm⟩|⟨hi,hk,hl,hm⟩⟩
  · exact pair_neg o.base.mat o.ij (o.peak hi e.symm hk hl hm)
  apply opp_symm.mpr
  apply pair_neg o.base.mat o.ij
  apply o.peak <;> simp only [change_rev H a _ p q,neg_pos,neg_inj,neg_lt_neg_iff]
  · exact hi
  · exact e.symm
  · exact hk
  · exact hl
  exact hm

private lemma Frame.triangle (o : Frame H a A i j k l m)
    (hp : Duo (change7 H a i p q) (change7 H a j p q) (change7 H a k p q)
      (change7 H a l p q) (change7 H a m p q))
    (hr : Duo (change7 H a i r q) (change7 H a j r q) (change7 H a k r q)
      (change7 H a l r q) (change7 H a m r q))
    (hs : Duo (change7 H a i r p) (change7 H a j r p) (change7 H a k r p)
      (change7 H a l r p) (change7 H a m r p)) : False := by
  apply mul_ne_zero ne_two_k7 (cnz7 o.base.mat i j r)
  linear_combination o.opposed hr + o.opposed hs - o.opposed hp



private lemma Ends.turn (e : Ends H a A i j k l m p q) :
    Ends H a A k l i j m q p := by
  refine ⟨e.toFrame.flip,e.lowQ,e.lowP,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only [change_rev H a _ p q,neg_pos,neg_lt_zero,neg_le_neg_iff,neg_inj]
  · exact e.neg
  · exact e.pos
  · exact e.snd
  · exact e.fst
  · exact e.hi
  exact e.lo

private lemma Ends.swap (e : Ends H a A i j k l m p q) :
    Ends H a A j i k l m p q :=
  ⟨e.toFrame.swap,e.lowP,e.lowQ,e.pos.trans_eq e.fst.symm,e.neg,e.fst.symm,e.snd,
    e.lo,e.hi.trans_eq e.fst.symm⟩

private lemma Ends.duoJ (e : Ends H a A i j k l m p q)
    (hc : change7 H a k p q < change7 H a m p q) :
    Duo (change7 H a k p q) (change7 H a l p q) (change7 H a i p q)
      (change7 H a j p q) (change7 H a m p q) :=
  ⟨e.snd.symm,.inr ⟨e.neg,e.neg.trans e.pos,(e.neg.trans e.pos).trans_eq e.fst.symm,hc⟩⟩

private lemma Ends.duoI (e : Ends H a A i j k l m p q)
    (hc : change7 H a m p q < change7 H a i p q) :
    Duo (change7 H a i p q) (change7 H a j p q) (change7 H a k p q)
      (change7 H a l p q) (change7 H a m p q) :=
  ⟨e.fst.symm,.inl ⟨e.pos,e.neg.trans e.pos,e.snd.trans_lt (e.neg.trans e.pos),hc⟩⟩

private def Inner (H : Matrix (ZMod 7) (ZMod 7) ℂ) (a A : ZMod 7) : Prop :=
  ∃ i j k l m p q, Ends H a A i j k l m p q ∧ change7 H a k p q < change7 H a m p q ∧
    change7 H a m p q < change7 H a i p q

private lemma Frame.binary (o : Frame H a A i j k l m) (hn : ¬ Inner H a A)
    (hp : MinCol H a p) (hq : MinCol H a q) (h : Across H a p q) :
    Binary (change7 H a i p q) (change7 H a j p q) (change7 H a k p q)
      (change7 H a l p q) (change7 H a m p q) := by
  obtain ⟨x,y,z,u,v,e⟩ := o.base.ends hp hq h
  have ht : change7 H a v p q = change7 H a x p q ∨ change7 H a v p q = change7 H a z p q := by
    rcases e.lo.eq_or_lt with he|he
    · exact .inr he.symm
    rcases e.hi.eq_or_lt with he'|he'
    · exact .inl he'
    exact (hn ⟨_,_,_,_,_,_,_,e,he,he'⟩).elim
  have aux (w) (hw : w ∉ layer H a) :
      change7 H a w p q = change7 H a x p q ∨ change7 H a w p q = change7 H a z p q := by
    have hv := (e.cov w).mp hw
    have := e.fst
    have := e.snd
    grind only
  exact ⟨_,_,e.pos,e.neg,aux i o.out,aux j o.swap.out,aux k o.flip.out,
    aux l o.flip.swap.out,aux m o.rotate.out⟩

private lemma Ends.near (e : Ends H a A i j k l m p q)
    (hb : change7 H a k p q < change7 H a m p q)
    (ha : change7 H a m p q < change7 H a i p q)
    (hp : Across H a r p) (hq : Across H a r q) :
    0 < change7 H a i r q ∧ 0 < change7 H a j r q := by
  have h1 := e.toFrame.fork hq
  have h2 := e.toFrame.fork hp
  have ht := e.toFrame.triangle (r:=r) (e.duoI ha)
  have hu := e.toFrame.flip.triangle (r:=r) (e.duoJ hb)
  simp only [change_sub H a _ p q r,e.fst,e.snd] at h2 ht hu
  obtain ⟨h,_,h',_⟩ := both e.pos e.neg hb ha h1 h2 ht hu
  exact ⟨h',h'.trans_eq h⟩

private lemma Ends.no_third (e : Ends H a A i j k l m p q) (hn : ¬Inner H a A)
    (ha : change7 H a m p q = change7 H a i p q)
    (hr : MinCol H a r) (hp : Across H a r p) (hq : Across H a r q) : False := by
  have h1 := e.toFrame.fork hq
  have h2 := e.toFrame.fork hp
  have h3 := e.toFrame.binary hn hr e.lowQ hq
  have h4 := e.toFrame.binary hn hr e.lowP hp
  have hu := e.toFrame.flip.triangle (r:=r) (e.duoJ ((e.neg.trans e.pos).trans_eq ha.symm))
  simp only [change_sub H a _ p q r,e.fst,e.snd,ha] at h2 h4 hu
  exact bin_bad e.pos e.neg h3 h4 h1 h2 hu

private def Guard (H : Matrix (ZMod 7) (ZMod 7) ℂ) (a q i j : ZMod 7) :=
  ∀ r, Below H a q r ∨ (0 < change7 H a i r q ∧ 0 < change7 H a j r q)

private lemma Ends.guarded (e : Ends H a A i j k l m p q)
    (h : ∀ r, MinCol H a r → Across H a r p → Across H a r q →
      0 < change7 H a i r q ∧ 0 < change7 H a j r q) :
    Guard H a q i j := by
  intro s
  obtain ⟨r,hr,hrs⟩ := min_col_exists a s H
  by_cases hq : Below H a q r
  · exact .inl (hq.trans hrs)
  right
  have hv : 0 < change7 H a i r q ∧ 0 < change7 H a j r q := by
    by_cases hp : Below H a p r
    · have h1 := e.pos
      have h2 := e.fst
      have hi := hp i
      have hj := hp j
      unfold change7 at *
      constructor <;> linarith
    exact h r hr ⟨fun e' => hp (e.lowP r e'),hp⟩ ⟨fun e' => hq (e.lowQ r e'),hq⟩
  exact ⟨hv.1.trans_le (sub_le_sub (hrs i) le_rfl),hv.2.trans_le (sub_le_sub (hrs j) le_rfl)⟩



private lemma Frame.sum (o : Frame H a A i j k l m) (F : ZMod 7 → k7)
    (h : ∑ t, F t = 0) :
    F a + F A + F i + F j + F k + F l + F m = 0 := by
  have h₁ : (layer H a)ᶜ = {i,j,k,l,m} := by
    ext t; simp only [mem_compl,o.cov t,mem_insert,mem_singleton]
  have hh := (sum_compl_add_sum (layer H a) F).trans h
  rw [h₁,o.base.eq,sum_insert (by simp [o.ij,o.ik,o.il,o.im]),
    sum_insert (by simp [o.jk,o.jl,o.jm]),sum_insert (by simp [o.kl,o.km]),sum_pair o.lm,
    sum_pair o.base.pair] at hh
  linear_combination hh

private lemma Frame.change_eq (o : Frame H a A i j k l m)
    (hi : change7 H a i p q = 0) (hj : change7 H a j p q = 0)
    (hk : change7 H a k p q = 0) (hl : change7 H a l p q = 0)
    (hm : change7 H a m p q = 0) : wt Hᵀ p = wt Hᵀ q := by
  have hv (t) : gap H t a p = gap H t a q := by
    apply sub_eq_zero.mp
    change change7 H a t p q = 0
    by_cases he : t ∈ layer H a
    · exact change_zero ((mem_layer _ _).mp he) _ _
    have := (o.cov t).mp he
    grind only
  exact Below.eq o.base.mat (fun t => (hv t).le) (fun t => (hv t).ge)

private lemma change_col (he : wt Hᵀ r = wt Hᵀ q) (a i p) :
    change7 H a i p q = change7 H a i p r := by
  simp only [change7,gap,← wt_transpose (H:=H),he]

variable {Q : ZMod 7}

private lemma Base.twins (b : Base H a A) (he : floorSet H i a = layer Hᵀ q) :
    ∃ Q, q ≠ Q ∧ layer Hᵀ q = {q,Q} := by
  have hc := floor_bound b.mat i a
  rw [he] at hc
  have hh : (layer Hᵀ q).card = 2 := le_antisymm (b.small q) hc
  obtain ⟨s,t,hs,ht⟩ := card_eq_two.mp hh
  have hq : q ∈ layer Hᵀ q := (mem_layer _ _).mpr rfl
  simp only [ht,mem_insert,mem_singleton] at hq
  rcases hq with rfl|rfl
  · exact ⟨t,hs,ht⟩
  exact ⟨s,hs.symm,ht.trans (pair_comm _ _)⟩

private lemma Base.twin_signs (b : Base H a A) (hne : q ≠ Q)
    (he : floorSet H i a = {q,Q}) :
    code7 Hᵀ q Q i = -code7 Hᵀ q Q a ∧ code7 Hᵀ q Q A = code7 Hᵀ q Q a := by
  have h₁ := pair_neg b.mat.transpose hne he
  have h₂ := pair_neg b.mat.transpose hne (p:=A) (q:=i) (by simpa [floorSet,gap,b.row] using he)
  exact ⟨h₁,neg_injective (h₂.symm.trans h₁)⟩

private lemma Ends.twin_group (e : Ends H a A i j k l m p q)
    (hh : change7 H a k p q < change7 H a m p q)
    (he : wt Hᵀ Q = wt Hᵀ q) :
    code7 Hᵀ q Q k = code7 Hᵀ q Q l := by
  have h₁ := e.toFrame.flip.opposed (e.duoJ hh)
  have h₂ := e.toFrame.flip.opposed (p:=p) (q:=Q) (by
    simp only [← change_col he]
    exact e.duoJ hh)
  have hc := cross_codes e.base.mat k l q Q
  rw [h₁,h₂,div_self (neg_ne_zero.mpr (cnz7 e.base.mat _ _ _)),div_eq_iff
    (cnz7 e.base.mat.transpose _ _ _),one_mul] at hc
  exact hc.symm

private lemma Ends.no_isolated (e : Ends H a A i j k l m p q)
    (hh : change7 H a k p q < change7 H a m p q)
    (hi : floorSet H i a = layer Hᵀ q) (hj : floorSet H j a = layer Hᵀ q) : False := by
  obtain ⟨Q,hq,he⟩ := e.base.twins hi
  have hv := (mem_layer _ _).mp (show Q ∈ layer Hᵀ q by rw [he]; simp)
  have hu := e.twin_group hh hv
  obtain ⟨h₁,h₂⟩ := e.base.twin_signs hq (hi.trans he)
  have h₃ := (e.base.twin_signs hq (hj.trans he)).1
  obtain ⟨h₄,h₅⟩ := codes_sum e.base.mat.transpose hq hv.symm
  have h₆ := e.toFrame.sum _ h₄
  have h₇ := e.toFrame.sum _ h₅
  simp only [h₁,h₂,h₃,hu,inv_neg] at h₆ h₇
  have hn := cnz7 e.base.mat.transpose q Q
  exact three_distinct_squares (hn l) (hn l) (hn m) (by linear_combination h₆)
    (by linear_combination h₇) rfl



private lemma Guard.low (h : Guard H a q i j) (r) : 0 ≤ change7 H a i r q := by
  rcases h r with hv|hv
  · exact sub_nonneg.mpr (hv i)
  exact hv.1.le

private lemma Guard.start (h : Guard H a q i j) (he : change7 H a i r q = 0) :
    ∀ x, 0 ≤ change7 H a x r q :=
  fun x => sub_nonneg.mpr (((h r).resolve_right fun ht => ht.1.ne' he) x)

private lemma Guard.support (h : Guard H a q i j) (r) :
    r ∈ floorSet H i a ↔ change7 H a i r q = 0 := by
  rw [floor_mem,change7,sub_eq_zero]
  exact ⟨fun e => le_antisymm (e q) (sub_nonneg.mp (h.low r)),
    fun e t => e.trans_le (sub_nonneg.mp (h.low t))⟩

private lemma Guard.isolated (h : Guard H a q i j)
    (he : ∀ r, change7 H a i r q = 0 → wt Hᵀ r = wt Hᵀ q) :
    floorSet H i a = layer Hᵀ q := by
  ext r
  rw [h.support,mem_layer]
  exact ⟨he r,fun e => by rw [change_col e]; simp [change7]⟩

private def Step (H : Matrix (ZMod 7) (ZMod 7) ℂ) (a i j k l m q : ZMod 7) : Prop :=
  ∃ v, change7 H a i v q = 0 ∧ change7 H a j v q = 0 ∧ 0 < change7 H a m v q ∧
    change7 H a k v q = change7 H a m v q ∧ change7 H a l v q = change7 H a m v q

private lemma Ends.isolated (e : Ends H a A i j k l m p q)
    (hb : change7 H a k p q < change7 H a m p q)
    (ha : change7 H a m p q < change7 H a i p q)
    (hn : ¬Step H a i j k l m q) : floorSet H i a = layer Hᵀ q := by
  have hg := e.guarded (fun _ _ => e.near hb ha)
  apply hg.isolated
  intro r hr
  have hu := hg.start hr
  have hf := e.toFrame.rep r q
  have hh := e.toFrame.rep r p
  have ht := e.toFrame.flip.triangle (r:=r) (e.duoJ hb)
  simp only [change_sub H a _ p q r,e.fst,e.snd,hr] at hf hh ht
  obtain ⟨hj,hk,hl⟩ := flat_start e.pos e.neg hb ha ⟨hu j,hu k,hu l,hu m⟩ hf hh ht
  rcases (hu m).eq_or_lt with h|h
  · exact e.toFrame.change_eq hr hj ((hk.trans hl).trans h.symm) (hl.trans h.symm) h.symm
  exact (hn ⟨r,hr,hj,h,hk.trans hl,hl⟩).elim

private lemma Ends.step (e : Ends H a A i j k l m p q)
    (hb : change7 H a k p q < change7 H a m p q)
    (ha : change7 H a m p q < change7 H a i p q) :
    Step H a i j k l m q := by
  by_contra hn
  apply e.no_isolated hb (e.isolated hb ha hn)
  apply e.swap.isolated hb (ha.trans_eq e.fst.symm)
  rintro ⟨v,hj,hi,hs⟩
  exact hn ⟨v,hi,hj,hs⟩

private lemma Ends.split_one (e : Ends H a A i j k l m p q)
    (hb : change7 H a k p q < change7 H a m p q)
    (ha : change7 H a m p q < change7 H a i p q)
    (h : change7 H a j r q < change7 H a i r q) :
    change7 H a k r q = change7 H a m r q ∧ change7 H a l r q = change7 H a m r q ∧
      change7 H a i r q < change7 H a m r q := by
  obtain ⟨v,hi,hj,hm,hk,hl⟩ := e.step hb ha
  have hf := e.toFrame.rep r q
  have hg := e.toFrame.rep r p
  have hv := e.toFrame.rep r v
  have ht := e.toFrame.flip.triangle (r:=r) (e.duoJ hb)
  have hz := (e.swap.guarded (fun _ _ => e.swap.near hb (ha.trans_eq e.fst.symm))).low r
  simp only [change_sub H a _ p q r,e.fst,e.snd] at hg ht
  simp only [change_sub H a _ v q r,hi,hj,hk,hl] at hv
  obtain ⟨hk',hl',hm'⟩ := split_tail e.pos e.neg hb hm hz h hf hg hv ht
  exact ⟨hk'.trans hl',hl',hm'⟩

private lemma Ends.split (e : Ends H a A i j k l m p q)
    (hb : change7 H a k p q < change7 H a m p q)
    (ha : change7 H a m p q < change7 H a i p q) :
    ∃ r, change7 H a i r q ≠ change7 H a j r q ∧
      change7 H a k r q = change7 H a m r q ∧ change7 H a l r q = change7 H a m r q ∧
      change7 H a i r q < change7 H a m r q ∧ change7 H a j r q < change7 H a m r q := by
  have ne : ∃ r, change7 H a i r q ≠ change7 H a j r q := by
    by_contra! he
    apply e.toFrame.ne
    ext r
    have hv := he r
    have ht := he 0
    simp only [change7,gap,wt_zero e.base.mat] at hv ht
    linarith
  obtain ⟨r,hr⟩ := ne
  refine ⟨r,hr,?_⟩
  rcases lt_or_gt_of_ne hr with h|h
  · obtain ⟨u,v,w⟩ := e.swap.split_one hb (ha.trans_eq e.fst.symm) h
    exact ⟨u,v,h.trans w,w⟩
  obtain ⟨u,v,w⟩ := e.split_one hb ha h
  exact ⟨u,v,w,h.trans w⟩

private lemma no_inner (hi : Inner H a A) : False := by
  obtain ⟨i,j,k,l,m,p,q,e,hb,ha⟩ := hi
  obtain ⟨r,hr,rk,rl,ri,rj⟩ := e.split hb ha
  obtain ⟨s,hs,si,sj,sk,sl⟩ := e.turn.split (by simp only [change_rev H a _ p q,
    neg_lt_neg_iff,ha]) (by simp only [change_rev H a _ p q,neg_lt_neg_iff,hb])
  have ht := e.toFrame.rep r s
  have h₁ (x) : change7 H a x r s = change7 H a x r q -
      (change7 H a x p q + change7 H a x s p) := by unfold change7; ring
  simp only [h₁,e.fst,e.snd,rk,rl,si,sj] at ht
  exact split_end hb ha ri rj hr sk sl hs ht



private structure BinaryEnds (H : Matrix (ZMod 7) (ZMod 7) ℂ) (a A i j k l m p q : ZMod 7)
    : Prop extends Ends H a A i j k l m p q where
  top : change7 H a m p q = change7 H a i p q

private lemma BinaryEnds.swap (e : BinaryEnds H a A i j k l m p q) :
    BinaryEnds H a A j i k l m p q := ⟨e.toEnds.swap,e.top.trans e.fst.symm⟩

private lemma BinaryEnds.rot (e : BinaryEnds H a A i j k l m p q) :
    BinaryEnds H a A m j k l i p q :=
  ⟨⟨e.toFrame.rotate,e.lowP,e.lowQ,e.pos.trans_eq e.top.symm,e.neg,e.fst.trans e.top.symm,
    e.snd,(e.neg.trans e.pos).le,e.top.ge⟩,e.top.symm⟩

private lemma BinaryEnds.hh (e : BinaryEnds H a A i j k l m p q) :
    change7 H a k p q < change7 H a m p q := (e.neg.trans e.pos).trans_eq e.top.symm

private lemma BinaryEnds.dich (e : BinaryEnds H a A i j k l m p q) (s) :
    Below H a q s ∨ Below H a p s := by
  obtain ⟨r,hr,hs⟩ := min_col_exists a s H
  by_cases hq : Below H a q r
  · exact .inl (hq.trans hs)
  by_cases hp : Below H a p r
  · exact .inr (hp.trans hs)
  exact (e.no_third no_inner e.top hr ⟨fun h => hp (e.lowP _ h),hp⟩
    ⟨fun h => hq (e.lowQ _ h),hq⟩).elim

private lemma BinaryEnds.guard (e : BinaryEnds H a A i j k l m p q) :
    Guard H a q i j :=
  e.guarded fun _ hr hp hq => (e.no_third no_inner e.top hr hp hq).elim

private lemma BinaryEnds.detour (e : BinaryEnds H a A i j k l m p q)
    (hi : change7 H a i r q = 0)
    (hj : change7 H a j r q = 0)
    (hn : wt Hᵀ r ≠ wt Hᵀ q) :
    0 < change7 H a m r q ∧ change7 H a k r q = change7 H a m r q ∧
      change7 H a l r q = change7 H a m r q := by
  have hh := e.guard.start hi
  have hf := e.toFrame.rep r q
  have hg := e.toFrame.rep r p
  have ht := e.toFrame.flip.triangle (r:=r) (e.duoJ e.hh)
  simp only [change_sub H a _ p q r,e.fst,e.snd,hi,hj] at hf hg ht
  have hs : 0 < change7 H a k r q ∨ 0 < change7 H a l r q ∨ 0 < change7 H a m r q := by
    by_contra! h
    exact hn (e.toFrame.change_eq hi hj (le_antisymm h.1 (hh _))
      (le_antisymm h.2.1 (hh _)) (le_antisymm h.2.2 (hh _)))
  obtain ⟨h₁,h₂,h₃⟩ := high_tail e.pos e.neg e.hh le_rfl le_rfl hs hf hg ht
  exact ⟨h₃,h₁.trans h₂,h₂⟩

private lemma BinaryEnds.at_zero (e : BinaryEnds H a A i j k l m p q)
    (hi : change7 H a i r q = 0) :
    change7 H a j r q = 0 ∨ change7 H a m r q = 0 := by
  have hh := e.guard.start hi
  have h := (e.toFrame.rep r p).2.2.2.2.2.1
  simp only [change_sub H a _ p q r,hi,e.top,e.fst,e.snd] at h
  have h₁ := e.pos
  have h₂ := e.neg
  have h₃ := hh j
  have h₄ := hh k
  have h₅ := hh l
  have h₆ := hh m
  grind only

private def Jump (H : Matrix (ZMod 7) (ZMod 7) ℂ) (a i j k l m q v : ZMod 7) :=
  change7 H a i v q = 0 ∧ change7 H a j v q = 0 ∧ 0 < change7 H a m v q ∧
    change7 H a k v q = change7 H a m v q ∧ change7 H a l v q = change7 H a m v q

private lemma BinaryEnds.start (e : BinaryEnds H a A i j k l m p q) :
    ∃ i' j' k' l' m' v, BinaryEnds H a A i' j' k' l' m' p q ∧
      Jump H a i' j' k' l' m' q v := by
  have aux {x y t} (w : BinaryEnds H a A x y k l t p q)
      (h : floorSet H x a ≠ layer Hᵀ q) :
      ∃ i' j' k' l' m' v, BinaryEnds H a A i' j' k' l' m' p q ∧
        Jump H a i' j' k' l' m' q v := by
    by_cases hh : ∀ r, change7 H a x r q = 0 → wt Hᵀ r = wt Hᵀ q
    · exact (h (w.guard.isolated hh)).elim
    push Not at hh
    obtain ⟨r,hx,hr⟩ := hh
    rcases w.at_zero hx with hy|ht
    · exact ⟨_,_,_,_,_,r,w,hx,hy,w.detour hx hy hr⟩
    exact ⟨_,_,_,_,_,r,w.swap.rot,ht,hx,w.swap.rot.detour ht hx hr⟩
  by_cases h : floorSet H i a = layer Hᵀ q
  · exact aux e.swap fun h' => e.no_isolated e.hh h h'
  exact aux e h

private lemma BinaryEnds.rigid (e : BinaryEnds H a A i j k l m p q)
    (h : Jump H a i j k l m q v) : floorSet H m a = layer Hᵀ q := by
  apply e.rot.guard.isolated
  intro r hr
  by_contra hn
  have hh := (e.toFrame.rep r v).2.2.2.2.2.2.2.2.2
  obtain ⟨vi,vj,vm,vk,vl⟩ := h
  simp only [change_sub H a _ v q r,vi,vj,vk,vl,hr] at hh
  rcases e.rot.at_zero hr with hj|hi
  · obtain ⟨h₁,h₂,h₃⟩ := e.rot.detour hr hj hn
    grind only
  obtain ⟨h₁,h₂,h₃⟩ := e.swap.rot.detour hr hi hn
  grind only



private lemma BinaryEnds.other_eq (e : BinaryEnds H a A i j k l m p q)
    (h : Jump H a i j k l m q v) (hs : change7 H a k s p = 0) :
    change7 H a i s p = change7 H a j s p := by
  have hh : Below H a p s := by
    rcases e.dich s with hh|hh
    · have hi := hh k
      have hj := e.neg
      unfold change7 at hs hj
      linarith
    exact hh
  have hu := e.toFrame.rep s q
  have hv := e.toFrame.rep s v
  have h₁ (x) : change7 H a x s q = change7 H a x s p + change7 H a x p q := by
    unfold change7; ring
  obtain ⟨vi,vj,vm,vk,vl⟩ := h
  simp only [change_sub H a _ v q s,h₁,hs,e.fst,e.snd,e.top,vi,vj,vk,vl] at hu hv
  have hx : 0 ≤ change7 H a i s p := sub_nonneg.mpr (hh _)
  have hy : 0 ≤ change7 H a j s p := sub_nonneg.mpr (hh _)
  have hz : 0 ≤ change7 H a l s p := sub_nonneg.mpr (hh _)
  have ht : 0 ≤ change7 H a m s p := sub_nonneg.mpr (hh _)
  have ha := e.pos
  have hb := e.neg
  have ht' := hu.2.2.2.2.1
  have hl := hu.2.2.2.2.2.2.2.1
  have hv' := hv.2.1
  have hu' := hu.2.1
  replace hv := hv.1
  replace hu := hu.1
  grind only

private lemma BinaryEnds.anchor (e : BinaryEnds H a A i j k l m p q)
    (h : Jump H a i j k l m q v) :
    ∃ s, s ≠ p ∧ change7 H a i s q = change7 H a j s q ∧ 0 < change7 H a i s q := by
  have h₁ (w) : 0 ≤ change7 H a k w p := by
    rcases e.dich w with hw|hw
    · have := hw k
      have h₂ := e.neg
      unfold change7 at *
      linarith
    exact sub_nonneg.mpr (hw k)
  obtain ⟨s,hs,hw⟩ := wt_extreme e.base.mat.transpose a p a k
  simp only [wt_transpose] at hw
  have he : change7 H a k s p = 0 := le_antisymm (by unfold change7 gap; linarith) (h₁ s)
  have hh : 0 ≤ change7 H a i s p := by
    rcases e.dich s with hl|hl
    · have := hl k
      have h₂ := e.neg
      unfold change7 at he h₂
      linarith
    exact sub_nonneg.mpr (hl i)
  have h₂ := e.other_eq h he
  have h₃ := e.fst
  have h₄ := e.pos
  refine ⟨s,hs,?_,?_⟩ <;> unfold change7 at h₂ h₃ h₄ hh ⊢ <;> linarith

private lemma equal_few (h : CHad H) (he : wt H i ≠ wt H j) (x : ℝ)
    {D : Finset (ZMod 7)} (hd : ∀ s ∈ D, gap H i j s = x) : D.card ≤ 5 := by
  by_contra! hh
  have hs : ∃ s, gap H i j s ≠ x := by
    by_contra! hn
    have hz := hn 0
    rw [gap,wt_zero h,wt_zero h,sub_self] at hz
    exact he (funext fun s => sub_eq_zero.mp ((hn s).trans hz.symm))
  obtain ⟨s,hs⟩ := hs
  have hi : s ∉ D := fun hm => hs (hd s hm)
  have cov : insert s D = univ := by
    apply eq_univ_of_card
    rw [card_insert_of_notMem hi,ZMod.card]
    have := card_le_univ (insert s D)
    rw [card_insert_of_notMem hi,ZMod.card] at this
    omega
  have hv (u) (hu : u ≠ s) : gap H i j u = x :=
    hd _ ((mem_insert.mp (show u ∈ insert s D by rw [cov]; exact mem_univ _)).resolve_left hu)
  obtain ⟨u,hu,eu⟩ := wt_extreme h.transpose j s i j
  obtain ⟨w,hw,ew⟩ := wt_extreme h.transpose j s j i
  have h₁ := hv u hu
  have h₂ := hv w hw
  simp only [wt_transpose] at eu ew
  unfold gap at h₁ h₂ hs
  exact hs (by linarith)



private lemma BinaryEnds.small (e : BinaryEnds H a A i j k l m p q)
    (h : Jump H a i j k l m q v) : (floorSet H i a).card ≤ 3 := by
  obtain ⟨s,hs,he,hpos⟩ := e.anchor h
  have hp : p ∉ floorSet H i a := fun hx => e.pos.ne' ((e.guard.support p).mp hx)
  have hn : s ∉ floorSet H i a := fun hx => hpos.ne' ((e.guard.support s).mp hx)
  have hh : ∀ t ∈ insert s (insert p (floorSet H i a)), gap H i j t = gap H i j q := by
    intro t ht
    have heq : change7 H a i t q = change7 H a j t q := by
      rcases mem_insert.mp ht with rfl|ht
      · exact he
      rcases mem_insert.mp ht with rfl|ht
      · exact e.fst.symm
      have hi := (e.guard.support _).mp ht
      rcases e.at_zero hi with hj|hm
      · exact hi.trans hj.symm
      have eq := (e.rot.guard.support t).mpr hm
      rw [e.rigid h,mem_layer] at eq
      rw [change_col eq,change_col eq]
      simp [change7]
    unfold change7 gap at heq
    unfold gap
    linarith
  have hd := equal_few e.base.mat e.toFrame.ne _ hh
  rw [card_insert_of_notMem (by simp [hs,hn]),card_insert_of_notMem hp] at hd
  omega

private lemma BinaryEnds.floor3 (e : BinaryEnds H a A i j k l m p q)
    (h : Jump H a i j k l m q v) (hq : q ≠ Q) (he : layer Hᵀ q = {q,Q}) :
    floorSet H i a = {q,Q,v} := by
  have hi := h.1
  have hm := h.2.2.1
  have hn : v ∉ layer Hᵀ q := by
    intro hv
    rw [change_col ((mem_layer _ _).mp hv)] at hm
    simp [change7] at hm
  rw [he] at hn
  simp only [mem_insert,mem_singleton,not_or] at hn
  symm
  apply eq_of_subset_of_card_le
  · have hu : wt Hᵀ Q = wt Hᵀ q := (mem_layer _ _).mp (by rw [he]; simp)
    simp only [insert_subset_iff,singleton_subset_iff,e.guard.support]
    exact ⟨by simp [change7],by rw [change_col hu]; simp [change7],hi⟩
  rw [card_eq_three.mpr ⟨q,Q,v,hq,Ne.symm hn.1,Ne.symm hn.2,rfl⟩]
  exact e.small ⟨hi,h.2⟩



private lemma Frame.high3 (o : Frame H a A i j k l m)
    (h : Jump H a i j k l m q v) : floorSet Hᵀ q v = {k,l,m} := by
  obtain ⟨hi,hj,hm,hk,hl⟩ := h
  apply floor_peak (a:=a) (i:=m) (by simp)
  · simp [hk,hl]
  intro x hx
  simp only [mem_insert,mem_singleton,not_or] at hx
  by_cases e : x ∈ layer H a
  · rw [change_zero ((mem_layer _ _).mp e)]
    exact hm
  have he := (o.cov _).mp e
  grind only

private lemma Frame.low4 (o : Frame H a A i j k l m)
    (h : Jump H a i j k l m q v) : floorSet Hᵀ v q = {a,A,i,j} := by
  obtain ⟨hi,hj,hm,hk,hl⟩ := h
  have h₁ := change_zero (H:=H) (a:=a) (i:=a) rfl v q
  have h₂ := change_zero o.base.row v q
  apply floor_peak (a:=a) (i:=i) (by simp)
  · simp only [mem_insert,mem_singleton,change_rev H a _ v q]
    grind only
  intro x hx
  simp only [mem_insert,mem_singleton,not_or] at hx
  have he := o.cover x
  rw [change_rev H a _ v q,change_rev H a i v q]
  grind only

private lemma BinaryEnds.column_total (e : BinaryEnds H a A i j k l m p q)
    (h : Jump H a i j k l m q v) (hq : q ≠ Q) (he : layer Hᵀ q = {q,Q}) :
    let F := code7 Hᵀ q Q
    F A = F a ∧ F i + F j = F a := by
  intro F
  have hu : wt Hᵀ Q = wt Hᵀ q := (mem_layer _ _).mp (by rw [he]; simp)
  have eh : F k = F l := e.twin_group e.hh hu
  obtain ⟨em,ea⟩ := e.base.twin_signs hq ((e.rigid h).trans he)
  have hv : v ∉ layer Hᵀ q := by
    intro hv
    have hm := h.2.2.1
    rw [change_col ((mem_layer _ _).mp hv)] at hm
    simp [change7] at hm
  rw [he] at hv
  simp only [mem_insert,mem_singleton,not_or] at hv
  have eq : Jump H a i j k l m Q v := by
    simpa only [Jump,← change_col hu] using h
  have h₁ := low_sum7 e.base.mat.transpose q v (Ne.symm hv.1)
  have h₂ := low_sum7 e.base.mat.transpose Q v (Ne.symm hv.2)
  rw [e.toFrame.high3 h,sum_insert (by simp [e.kl,e.km]),sum_pair e.lm] at h₁
  rw [e.toFrame.high3 eq,sum_insert (by simp [e.kl,e.km]),sum_pair e.lm] at h₂
  have hc (t) : code7 Hᵀ v Q t = F t * code7 Hᵀ v q t := by
    unfold F code7
    field_simp [lnz7 e.base.mat.transpose]
  rw [hc,hc,hc,eh] at h₂
  have h₃ : F m = F l := by
    apply mul_right_cancel₀ (cnz7 e.base.mat.transpose v q m)
    linear_combination h₂ - F l*h₁
  have hs := e.toFrame.sum F (codes_sum e.base.mat.transpose hq hu.symm).1
  change F A = F a at ea
  change F m = -F a at em
  rw [ea,eh,← h₃,em] at hs
  exact ⟨ea,by linear_combination hs⟩

private lemma low_ratios (h : CHad H) (hi : wt H i ≠ wt H a)
    (hq : q ≠ Q) (hv : v ≠ q) (hv' : v ≠ Q) (he : floorSet H i a = {q,Q,v}) :
    1 + code7 Hᵀ q Q i / code7 Hᵀ q Q a + code7 Hᵀ q v i / code7 Hᵀ q v a = 0 := by
  have hs := low_sum7 h i a (fun e => hi (congrArg _ e))
  rw [he,sum_insert (by simp [hq,hv.symm]),sum_pair hv'.symm] at hs
  rw [cross_codes h,cross_codes h,← div_self (cnz7 h a i q),← add_div,← add_div,
    add_assoc,hs,zero_div]



private lemma BinaryEnds.contradiction (e : BinaryEnds H a A i j k l m p q)
    (h : Jump H a i j k l m q v) : False := by
  obtain ⟨Q,hq,he⟩ := e.base.twins (e.rigid h)
  have hv : v ∉ layer Hᵀ q := by
    intro hv
    have hm := h.2.2.1
    rw [change_col ((mem_layer _ _).mp hv)] at hm
    simp [change7] at hm
  rw [he] at hv
  simp only [mem_insert,mem_singleton,not_or] at hv
  obtain ⟨ea,es⟩ := e.column_total h hq he
  have h₁ := e.floor3 h hq he
  have h₂ := e.swap.floor3 ⟨h.2.1,h.1,h.2.2⟩ hq he
  have ht := cnz7 e.base.mat.transpose
  let T := code7 Hᵀ q v
  have hh (t) (hu : wt H t = wt H a)
      (hf : code7 Hᵀ q Q t = code7 Hᵀ q Q a) : T i + T j = -3 * T t := by
    have hi := low_ratios e.base.mat (i:=i) (a:=t)
      (fun u => e.toFrame.out ((mem_layer _ _).mpr (u.trans hu))) hq hv.1 hv.2
      (by simpa [floorSet,gap,hu] using h₁)
    have hj := low_ratios e.base.mat (i:=j) (a:=t)
      (fun u => e.toFrame.swap.out ((mem_layer _ _).mpr (u.trans hu))) hq hv.1 hv.2
      (by simpa [floorSet,gap,hu] using h₂)
    have hx := congrArg₂ (· + ·) hi hj
    rw [show ∀ b c d e : k7, 1+b+c+(1+d+e) = 2+(b+d)+(c+e) by intros; ring,
      ← add_div,← add_div,es,hf,div_self (ht _ _ _)] at hx
    unfold T
    apply (div_eq_iff (ht q v t)).mp
    linear_combination hx
  have hs := low_sum7 e.base.mat.transpose v q hv.1
  have hx (x) (he : x ∉ layer H a) : a ≠ x ∧ A ≠ x := by
    simp only [e.base.eq,mem_insert,mem_singleton,not_or] at he
    exact ⟨Ne.symm he.1,Ne.symm he.2⟩
  obtain ⟨ai,Ai⟩ := hx i e.toFrame.out
  obtain ⟨aj,Aj⟩ := hx j e.toFrame.swap.out
  rw [e.toFrame.low4 h,sum_insert (by simp [e.base.pair,ai,aj]),sum_insert (by simp [Ai,Aj]),
    sum_pair e.ij] at hs
  change T a + (T A + (T i + T j)) = 0 at hs
  have ha := hh a rfl rfl
  have hA := hh A e.base.row ea
  apply mul_ne_zero ne_three_k7 (show T a ≠ 0 from ht _ _ _)
  linear_combination 2*ha + hA - 3*hs

private lemma no_binary (e : BinaryEnds H a A i j k l m p q) : False := by
  obtain ⟨_,_,_,_,_,_,w,h⟩ := e.start
  exact w.contradiction h

private lemma Base.bottom (b : Base H a A) : ∃ q, ∀ r, Below H a q r := by
  obtain ⟨q,hq,-⟩ := min_col_exists a 0 H
  refine ⟨q,fun r => ?_⟩
  obtain ⟨p,hp,hr⟩ := min_col_exists a r H
  by_cases he : Below H a q p
  · exact he.trans hr
  obtain ⟨i,j,k,l,m,e⟩ := b.ends hp hq ⟨fun h => he (hq _ h),he⟩
  exfalso
  rcases e.hi.eq_or_lt with h|h
  · exact no_binary ⟨e,h⟩
  rcases e.lo.eq_or_lt with h'|h'
  · exact no_binary ⟨e.turn,by simp only [change_rev H a _ p q,h']⟩
  exact no_inner ⟨_,_,_,_,_,_,_,e,h',h⟩



private lemma Base.inv (b : Base H a A) : Base (invertEntries H) a A := by
  refine ⟨chad_invert b.mat,b.pair,(layer_neg _).trans b.eq,?_,?_⟩
  · simp only [layer_neg,funext_iff,wt_neg,neg_inj]
    exact fun x hx y he => b.single x hx y (funext he)
  · intro v
    change (layer (invertEntries Hᵀ) v).card ≤ 2
    rw [layer_neg]
    exact b.small _

private lemma below_neg : Below (invertEntries H) a p q ↔ Below H a q p := by
  simp only [Below,gap,wt_neg,neg_sub_neg]
  exact forall_congr' fun _ => by constructor <;> intro he <;> linarith

private lemma change_neg (a i p q) :
    change7 (invertEntries H) a i p q = change7 H a i q p := by
  simp only [change7,gap,wt_neg]
  ring

private lemma Base.top (b : Base H a A) : ∃ p, ∀ r, Below H a r p := by
  obtain ⟨p,hp⟩ := b.inv.bottom
  exact ⟨p,fun r => below_neg.mp (hp r)⟩

private structure Span (H : Matrix (ZMod 7) (ZMod 7) ℂ) (a A p q : ZMod 7) : Prop
    extends Base H a A where
  bot : ∀ r, Below H a q r
  top : ∀ r, Below H a r p
  many : 6 ≤ countLayers Hᵀ

private lemma count_neg : countLayers (invertEntries H) = countLayers H := by
  classical
  have e : wt (invertEntries H) = (fun f => -f) ∘ wt H := by
    funext i j
    exact wt_neg _ _
  rw [countLayers,e,← image_image,card_image_of_injective _ neg_injective]
  rfl

private lemma Span.inv (e : Span H a A p q) : Span (invertEntries H) a A q p :=
  ⟨e.toBase.inv,fun r => below_neg.mpr (e.top r),fun r => below_neg.mpr (e.bot r),
    (show 6 ≤ countLayers (invertEntries Hᵀ) by rw [count_neg]; exact e.many)⟩

private lemma Span.lo (e : Span H a A p q) (i r) : 0 ≤ change7 H a i r q :=
  sub_nonneg.mpr (e.bot r i)

private lemma Span.hi (e : Span H a A p q) (i r) :
    change7 H a i r q ≤ change7 H a i p q :=
  sub_le_sub (e.top r i) le_rfl

private lemma Span.pos (e : Span H a A p q) (hi : i ∉ layer H a) :
    0 < change7 H a i p q := by
  by_contra! he
  have h (r) := le_antisymm ((e.hi i r).trans he) (e.lo i r)
  refine hi ((mem_layer _ _).mpr (funext fun r => ?_))
  have hr := h r
  have hz := h 0
  simp only [change7,gap,wt_zero e.mat] at hr hz
  linarith

private lemma Span.pq (e : Span H a A p q) : ¬Below H a p q := by
  obtain ⟨x,hx⟩ := card_pos.mp (e.toBase.card.symm ▸ (show 0 < 5 by decide) :
    0 < (layer H a)ᶜ.card)
  exact fun h => (e.pos (mem_compl.mp hx)).not_ge (sub_nonpos.mpr (h x))

private lemma Span.apart (e : Span H a A p q) : wt Hᵀ p ≠ wt Hᵀ q := by
  intro h
  apply e.pq
  intro i
  have hh := congrFun h i
  have ha := congrFun h a
  simp only [wt_transpose] at hh ha
  simp [gap,hh,ha]

private structure Box (H : Matrix (ZMod 7) (ZMod 7) ℂ) (a A i j k l m p q : ZMod 7) :
    Prop extends Frame H a A i j k l m where
  span : Span H a A p q
  eq : change7 H a j p q = change7 H a i p q
  ki : change7 H a k p q ≤ change7 H a i p q
  lk : change7 H a l p q ≤ change7 H a k p q
  ml : change7 H a m p q ≤ change7 H a l p q

private lemma Base.box (b : Base H a A) (hc : 6 ≤ countLayers Hᵀ) :
    ∃ i j k l m p q, Box H a A i j k l m p q := by
  obtain ⟨p,hp⟩ := b.top
  obtain ⟨q,hq⟩ := b.bottom
  have e : Span H a A p q := ⟨b,hq,hp,hc⟩
  obtain ⟨i,j,ij,hi,hj,hub⟩ := change_pair b.mat e.pq
  have hsub : ({i,j} : Finset _) ⊆ (layer H a)ᶜ := by
    have aux (x) (hx : 0 < change7 H a x p q) : x ∈ (layer H a)ᶜ :=
      mem_compl.mpr fun h => hx.ne' (change_zero ((mem_layer _ _).mp h) _ _)
    exact insert_subset (aux i hi) (singleton_subset_iff.mpr (aux j (hj.symm ▸ hi)))
  have hr : ((layer H a)ᶜ \ {i,j}).card = 3 := by
    rw [card_sdiff_of_subset hsub,b.card,card_eq_two.mpr ⟨i,j,ij,rfl⟩]
  obtain ⟨m,l,k,ml,mk,lk,hd,hm,hl⟩ := sorted_three hr fun x => change7 H a x p q
  have aux (x) (hx : x ∈ ({m,l,k} : Finset _)) : i ≠ x ∧ j ≠ x := by
    rw [← hd] at hx
    have hh := (mem_sdiff.mp hx).2
    simp only [mem_insert,mem_singleton,not_or] at hh
    exact ⟨Ne.symm hh.1,Ne.symm hh.2⟩
  obtain ⟨ik,jk⟩ := aux k (by simp)
  obtain ⟨il,jl⟩ := aux l (by simp)
  obtain ⟨im,jm⟩ := aux m (by simp)
  refine ⟨i,j,k,l,m,p,q,⟨⟨b,?_,ij,ik,il,im,jk,jl,jm,lk.symm,mk.symm,ml.symm⟩,
    e,hj,hub k,hl,hm⟩⟩
  intro t
  rw [← mem_compl,← sdiff_union_of_subset hsub,hd]
  simp only [mem_union,mem_insert,mem_singleton]
  grind only

private lemma Box.inv (e : Box H a A i j k l m p q) :
    Box (invertEntries H) a A i j k l m q p := by
  refine ⟨⟨e.base.inv,fun t => by rw [layer_neg]; exact e.cov _,e.ij,e.ik,e.il,e.im,e.jk,
    e.jl,e.jm,e.kl,e.km,e.lm⟩,e.span.inv,?_,?_,?_,?_⟩
  all_goals simp only [change_neg,e.eq,e.ki,e.lk,e.ml]

private lemma Box.swap (e : Box H a A i j k l m p q) : Box H a A j i k l m p q :=
  ⟨e.toFrame.swap,e.span,e.eq.symm,e.eq.symm ▸ e.ki,e.lk,e.ml⟩



private lemma four_order (h : CHad H) {D : Finset (ZMod 7)} (hc : 4 ≤ D.card)
    (x : ℝ) (hd : ∀ s ∈ D, gap H i j s = x) :
    (∀ s, x ≤ gap H i j s) ∨ (∀ s, gap H i j s ≤ x) := by
  by_contra! hn
  obtain ⟨⟨u,hu⟩,v,hv⟩ := hn
  have hlo (s) (hs : s ∈ floorSet H i j) : gap H i j s < x :=
    ((floor_mem.mp hs) u).trans_lt hu
  have hhi (s) (hs : s ∈ floorSet H j i) : x < gap H i j s := by
    have := (floor_mem.mp hs) v
    unfold gap at this hv ⊢
    linarith
  have hdis : Disjoint (floorSet H i j) (floorSet H j i) :=
    disjoint_left.mpr fun s hs ht => (hlo s hs).not_ge (hhi s ht).le
  have hs : floorSet H i j ∪ floorSet H j i ⊆ Dᶜ := by
    intro s hs
    exact mem_compl.mpr fun hm => (mem_union.mp hs).elim
      (fun he => (hlo _ he).ne (hd _ hm)) (fun he => (hhi _ he).ne (hd _ hm).symm)
  have hh := card_le_card hs
  rw [card_union_of_disjoint hdis,card_compl,ZMod.card] at hh
  have := floor_bound h i j
  have := floor_bound h j i
  omega

private lemma fixed_four_low (h : CHad H) (hne : wt H i ≠ wt H j)
    {D : Finset (ZMod 7)} (hc : D.card = 4) (x : ℝ) (hd : ∀ s ∈ D, gap H i j s = x)
    (hs : ∑ s ∈ D, code7 H j i s = 0) (hl : ∀ s, x ≤ gap H i j s) :
    ∀ s ∉ D, x < gap H i j s := by
  obtain ⟨u,hu⟩ := card_pos.mp (hc.symm ▸ (by decide : 0 < 4) : 0 < D.card)
  have hiff (s) : s ∈ floorSet H i j ↔ gap H i j s = x := by
    rw [floor_mem]
    exact ⟨fun hh => le_antisymm ((hh u).trans_eq (hd u hu)) (hl s),
      fun he v => he.trans_le (hl v)⟩
  have hsub : D ⊆ floorSet H i j := fun s hv => (hiff s).mpr (hd _ hv)
  have hh := equal_few h hne x (D:=floorSet H i j) (fun s hv => (hiff s).mp hv)
  intro s hv
  by_contra! hle
  have hm := (hiff s).mpr (le_antisymm hle (hl s))
  have he : floorSet H i j = insert s D := by
    symm
    apply eq_of_subset_of_card_le (insert_subset hm hsub)
    rwa [card_insert_of_notMem hv,hc]
  have ht := low_sum7 h i j (fun e => hne (congrArg (wt H) e))
  rw [he,sum_insert hv,hs,add_zero] at ht
  exact cnz7 h _ _ _ ht

private lemma fixed_four (h : CHad H) (hne : wt H i ≠ wt H j)
    {D : Finset (ZMod 7)} (hc : D.card = 4) (x : ℝ) (hd : ∀ s ∈ D, gap H i j s = x)
    (hs : ∑ s ∈ D, code7 H j i s = 0) (ht : ∑ s ∈ D, code7 H i j s = 0) :
    (∀ s ∉ D, x < gap H i j s) ∨ (∀ s ∉ D, gap H i j s < x) := by
  rcases four_order h hc.ge x hd with hh|hh
  · exact .inl (fixed_four_low h hne hc x hd hs hh)
  right
  have he (s) : gap H j i s = -gap H i j s := by unfold gap; ring
  have hw := fixed_four_low h hne.symm hc (-x) (fun s e => by rw [he,hd _ e]) ht
    (fun s => neg_le_neg (hh s) |>.trans_eq (he s).symm)
  simpa only [he,neg_lt_neg_iff] using hw

private lemma four_opposite (h : CHad H) (hne : wt H i ≠ wt H j)
    {P : ZMod 7} (hh : ({q,Q,p,P} : Finset _).card = 4)
    (x : ℝ) (hd : ∀ s ∈ ({q,Q,p,P} : Finset _), gap H i j s = x)
    (ha : code7 H i j q = -code7 H i j p) (hb : code7 H i j Q = -code7 H i j P) :
    (∀ s ∉ ({q,Q,p,P} : Finset _), x < gap H i j s) ∨
      (∀ s ∉ ({q,Q,p,P} : Finset _), gap H i j s < x) := by
  have he (s) : code7 H j i s = (code7 H i j s)⁻¹ := by rw [code7,code7,inv_div]
  have h₁ : q ∉ ({Q,p,P} : Finset _) := by
    intro e
    rw [insert_eq_of_mem e] at hh
    have := card_insert_le Q ({p,P} : Finset _)
    have := card_le_two (a:=p) (b:=P)
    omega
  rw [card_insert_of_notMem h₁] at hh
  have h₂ : Q ∉ ({p,P} : Finset _) := by
    intro e
    rw [insert_eq_of_mem e] at hh
    have := card_le_two (a:=p) (b:=P)
    omega
  have h₃ : p ≠ P := by
    intro e
    simp [e] at hh
    have := card_le_two (a:=Q) (b:=P)
    omega
  apply fixed_four h hne (by rwa [card_insert_of_notMem h₁]) x hd
  all_goals rw [sum_insert h₁,sum_insert h₂,sum_pair h₃]
  · simp only [he,ha,hb,inv_neg]; ring
  rw [ha,hb]; ring



private lemma Span.floor (e : Span H a A p q) (i r) :
    r ∈ floorSet H i a ↔ change7 H a i r q = 0 :=
  (floor_mem).trans ⟨fun h => sub_eq_zero.mpr (le_antisymm (h _) (e.bot r i)),
    fun h t => (sub_eq_zero.mp h).trans_le (e.bot t i)⟩

private lemma Box.cap (e : Box H a A i j k l m p q) (s t) :
    change7 H a k s t ≤ change7 H a k p q ∧
    change7 H a l s t ≤ change7 H a k p q ∧
    change7 H a m s t ≤ change7 H a k p q := by
  have aux (x) : change7 H a x s t ≤ change7 H a x p q :=
    sub_le_sub (e.span.top s x) (e.span.bot t x)
  exact ⟨aux k,(aux l).trans e.lk,(aux m).trans (e.ml.trans e.lk)⟩

private lemma Box.dual (e : Box H a A i j k l m p q)
    (h : change7 H a k p q < change7 H a i p q)
    (hs : s ∈ floorSet H i a) : s ∈ floorSet H j a := by
  have hi := e.span.pos e.toFrame.out
  have hu := (e.span.floor i s).mp hs
  have hj := e.eq
  have hc := e.cap p s
  have he := (e.toFrame.rep p s).1
  rw [change_sub H a i s q p,change_sub H a j s q p] at he
  rw [e.span.floor]
  have hl := e.span.lo j s
  grind only

private lemma Box.sign (e : Box H a A i j k l m p q)
    (h : change7 H a k p q < change7 H a i p q)
    (hs : s ∈ floorSet H i a) (ht : t ∈ floorSet H a i) :
    code7 H i j s = -code7 H i j t := by
  have hs' := e.dual h hs
  have ht' : t ∈ floorSet H a j := by
    rw [← floor_neg]
    exact e.inv.dual (by simpa only [change_neg] using h) (by rw [floor_neg]; exact ht)
  have aux (v) (lo : s ∈ floorSet H v a) (hi : t ∈ floorSet H a v) :
      change7 H a v t s = change7 H a v p q := by
    have h₁ := (floor_mem.mp hi) p
    have h₂ := e.span.top t v
    have h₃ := (e.span.floor _ _).mp lo
    unfold change7 gap at h₁ h₂ h₃ ⊢
    linarith
  have hi := aux i hs ht
  have hj := aux j hs' ht'
  have hc := e.cap t s
  have hv := e.span.pos e.toFrame.out
  have := e.eq
  exact pair_neg e.base.mat e.ij (e.toFrame.peak (p:=t) (q:=s) (by grind only)
    (by grind only) (by grind only) (by grind only) (by grind only))

private lemma second_floor (h : CHad H) (q : ZMod 7) (i a : ZMod 7) :
    ∃ Q, q ≠ Q ∧ Q ∈ floorSet H i a := by
  obtain ⟨u,hu,v,hv,huv⟩ := one_lt_card.mp (floor_bound h i a)
  by_cases e : q = u
  · exact ⟨v,e ▸ huv,hv⟩
  exact ⟨u,e,hu⟩

variable {P : ZMod 7}

private structure DoubleMax (H : Matrix (ZMod 7) (ZMod 7) ℂ)
    (a A i j k l m p q P Q : ZMod 7) : Prop extends Box H a A i j k l m p q where
  strict : change7 H a k p q < change7 H a i p q
  low : floorSet H i a = {q,Q}
  high : floorSet H a i = {p,P}
  qQ : q ≠ Q
  pP : p ≠ P
  sep : ∀ x ∈ ({q,Q} : Finset _), ∀ y ∈ ({p,P} : Finset _), x ≠ y
  split : ∀ s ∉ ({q,Q,p,P} : Finset _), change7 H a j s q < change7 H a i s q



private lemma Box.low_together (e : Box H a A i j k l m p q)
    (h : change7 H a k p q < change7 H a i p q) : floorSet H j a = floorSet H i a :=
  Subset.antisymm (fun _ hs => e.swap.dual (e.eq.symm ▸ h) hs) (fun _ hs => e.dual h hs)

private lemma Box.high_together (e : Box H a A i j k l m p q)
    (h : change7 H a k p q < change7 H a i p q) : floorSet H a j = floorSet H a i := by
  simpa only [floor_neg] using e.inv.low_together (by simpa only [change_neg] using h)

private lemma Box.shared (e : Box H a A i j k l m p q)
    (h : change7 H a k p q < change7 H a i p q)
    (hs : s ∈ floorSet H i a ∨ s ∈ floorSet H a i) :
    gap H i j s = gap H i j q := by
  rcases hs with hs|hs
  · have h₁ := (e.span.floor _ _).mp hs
    have h₂ := (e.span.floor _ _).mp (e.dual h hs)
    simp only [change7,gap] at h₁ h₂ ⊢
    linarith
  have h₁ := (e.span.inv.floor i s).mp (by rw [floor_neg]; exact hs)
  have h₂ := (e.span.inv.floor j s).mp (by rw [floor_neg,e.high_together h]; exact hs)
  rw [change_neg] at h₁ h₂
  have h₃ := e.eq
  simp only [change7,gap] at h₁ h₂ h₃ ⊢
  linarith

private lemma Box.separate (e : Box H a A i j k l m p q)
    (hs : s ∈ floorSet H i a) (ht : t ∈ floorSet H a i) : s ≠ t := by
  rintro rfl
  have hh := (floor_mem.mp ht) p
  have he := (e.span.floor _ _).mp hs
  have hp := e.span.pos e.toFrame.out
  unfold change7 gap at he hp hh
  linarith

private lemma Box.orient (e : Box H a A i j k l m p q)
    (h : change7 H a k p q < change7 H a i p q)
    (hq : ({q,Q} : Finset _) ⊆ floorSet H i a) (hp : ({p,P} : Finset _) ⊆ floorSet H a i)
    (qQ : q ≠ Q) (pP : p ≠ P)
    (hs : ∀ s ∉ ({q,Q,p,P} : Finset _), gap H i j q < gap H i j s) :
    DoubleMax H a A i j k l m p q P Q := by
  have aux (s) (he : s ∈ floorSet H i a ∨ s ∈ floorSet H a i) :
      s ∈ ({q,Q} : Finset _) ∨ s ∈ ({p,P} : Finset _) := by
    have hm : s ∈ ({q,Q,p,P} : Finset _) :=
      Classical.byContradiction fun hn => (hs s hn).ne (e.shared h he).symm
    simp only [mem_insert,mem_singleton] at hm ⊢
    tauto
  refine ⟨e,h,Subset.antisymm ?_ hq,Subset.antisymm ?_ hp,qQ,pP,
    fun _ hu _ hv => e.separate (hq hu) (hp hv),?_⟩
  · exact fun s he => (aux s (.inl he)).resolve_right fun ht => e.separate he (hp ht) rfl
  · exact fun s he => (aux s (.inr he)).resolve_left fun ht => e.separate (hq ht) he rfl
  intro s he
  have hv := hs s he
  unfold change7 gap at hv ⊢
  linarith

private lemma Box.double (e : Box H a A i j k l m p q)
    (h : change7 H a k p q < change7 H a i p q) :
    ∃ P Q, DoubleMax H a A i j k l m p q P Q ∨ DoubleMax H a A j i k l m p q P Q := by
  obtain ⟨Q,qQ,hQ⟩ := second_floor e.base.mat q i a
  obtain ⟨P,pP,hP⟩ := second_floor e.base.mat p a i
  have hq : q ∈ floorSet H i a := floor_mem.mpr fun s => e.span.bot s i
  have hp : p ∈ floorSet H a i := by
    rw [← floor_neg]; exact floor_mem.mpr fun s => e.span.inv.bot s i
  have u : ({q,Q} : Finset _) ⊆ floorSet H i a := insert_subset hq (singleton_subset_iff.mpr hQ)
  have v : ({p,P} : Finset _) ⊆ floorSet H a i := insert_subset hp (singleton_subset_iff.mpr hP)
  have hc := card_eq_four.mpr ⟨q,Q,p,P,qQ,e.separate hq hp,e.separate hq hP,
    e.separate hQ hp,e.separate hQ hP,pP,(rfl : ({q,Q,p,P} : Finset _) = _)⟩
  have hd (s) (hs : s ∈ ({q,Q,p,P} : Finset _)) : gap H i j s = gap H i j q := by
    apply e.shared h
    simp only [mem_insert,mem_singleton] at hs
    rcases hs with rfl|rfl|rfl|rfl
    · exact .inl hq
    · exact .inl hQ
    · exact .inr hp
    exact .inr hP
  refine ⟨P,Q,?_⟩
  rcases four_opposite e.base.mat e.toFrame.ne hc _ hd (e.sign h hq hp) (e.sign h hQ hP)
    with ha|ha
  · exact .inl (e.orient h u v qQ pP ha)
  right
  apply e.swap.orient (e.eq.symm ▸ h) (by rw [e.low_together h]; exact u)
    (by rw [e.high_together h]; exact v) qQ pP
  intro s hs
  have := ha s hs
  unfold gap at this ⊢
  linarith

private lemma DoubleMax.inv (e : DoubleMax H a A i j k l m p q P Q) :
    DoubleMax (invertEntries H) a A j i k l m q p Q P := by
  refine ⟨e.toBox.inv.swap,by rw [change_neg,change_neg,e.eq]; exact e.strict,
    by rw [floor_neg,e.toBox.high_together e.strict]; exact e.high,
    by rw [floor_neg,e.toBox.low_together e.strict]; exact e.low,e.pP,e.qQ,
    fun _ hv _ hu => (e.sep _ hu _ hv).symm,?_⟩
  intro s hs
  have hh := e.split s (by simp only [mem_insert,mem_singleton] at hs ⊢; tauto)
  rw [change_neg,change_neg,change_sub H a i s q p,change_sub H a j s q p,e.eq]
  linarith



private structure Tie (H : Matrix (ZMod 7) (ZMod 7) ℂ)
    (a A i j k l m q Q : ZMod 7) : Prop extends Frame H a A i j k l m where
  bot : ∀ r, Below H a q r
  qQ : q ≠ Q
  one : floorSet H i a = {q,Q}
  two : floorSet H j a = {q,Q}

private lemma DoubleMax.tie (e : DoubleMax H a A i j k l m p q P Q) :
    Tie H a A i j k l m q Q :=
  ⟨e.toFrame,e.span.bot,e.qQ,e.low,(e.toBox.low_together e.strict).trans e.low⟩

private lemma Frame.rotK (o : Frame H a A i j k l m) : Frame H a A i j l m k :=
  o.flip.rotate.swap.flip

private lemma Tie.rot (e : Tie H a A i j k l m q Q) : Tie H a A i j l m k q Q :=
  ⟨e.toFrame.rotK,e.bot,e.qQ,e.one,e.two⟩

private lemma Tie.zero (e : Tie H a A i j k l m q Q) :
    change7 H a i Q q = 0 ∧ change7 H a j Q q = 0 := by
  have aux (x) (hx : floorSet H x a = {q,Q}) : change7 H a x Q q = 0 :=
    sub_eq_zero.mpr (le_antisymm ((floor_mem.mp
      (show Q ∈ floorSet H x a by rw [hx]; simp)) q) (e.bot Q x))
  exact ⟨aux i e.one,aux j e.two⟩

private lemma Tie.ratios (e : Tie H a A i j k l m q Q) :
    code7 Hᵀ q Q A = code7 Hᵀ q Q a ∧ code7 Hᵀ q Q i = -code7 Hᵀ q Q a ∧
    code7 Hᵀ q Q j = -code7 Hᵀ q Q a := by
  obtain ⟨h₁,h₂⟩ := e.base.twin_signs e.qQ e.one
  exact ⟨h₂,h₁,(e.base.twin_signs e.qQ e.two).1⟩

private lemma Tie.distinct (e : Tie H a A i j k l m q Q) (he : wt Hᵀ Q = wt Hᵀ q) :
    code7 Hᵀ q Q k ≠ code7 Hᵀ q Q l := by
  obtain ⟨h₁,h₂,h₃⟩ := e.ratios
  obtain ⟨h₄,h₅⟩ := codes_sum e.base.mat.transpose e.qQ he.symm
  have h₆ := e.toFrame.sum _ h₄
  have h₇ := e.toFrame.sum _ h₅
  simp only [h₁,h₂,h₃,inv_neg] at h₆ h₇
  have hn := cnz7 e.base.mat.transpose q Q
  exact fun h => three_distinct_squares (hn k) (hn l) (hn m) (by linear_combination h₆)
    (by linear_combination h₇) (congrArg (· ^ 2) h)

private lemma Tie.positive (e : Tie H a A i j k l m q Q) (he : wt Hᵀ Q ≠ wt Hᵀ q) :
    0 < change7 H a k Q q := by
  have hk : 0 ≤ change7 H a k Q q := sub_nonneg.mpr (e.bot Q k)
  have hl : 0 ≤ change7 H a l Q q := sub_nonneg.mpr (e.bot Q l)
  have hm : 0 ≤ change7 H a m Q q := sub_nonneg.mpr (e.bot Q m)
  obtain ⟨hi,hj⟩ := e.zero
  have hn : change7 H a k Q q ≠ 0 ∨ change7 H a l Q q ≠ 0 ∨ change7 H a m Q q ≠ 0 :=
    or_iff_not_imp_left.mpr fun h => or_iff_not_imp_left.mpr fun h' => fun h'' =>
      he (e.toFrame.change_eq hi hj (not_ne_iff.mp h) (not_ne_iff.mp h') h'')
  by_contra! hx
  have hs := e.toFrame.rep Q q
  have hh : 0 < change7 H a l Q q ∧ 0 < change7 H a m Q q := by
    unfold Rep at hs
    grind only
  have hg : floorSet Hᵀ Q q = {a,A,i,j,k} := by
    have h₁ := change_zero (H:=H) (a:=a) (i:=a) rfl Q q
    have h₂ := change_zero e.base.row Q q
    apply floor_peak (a:=a) (i:=i) (by simp)
    · simp only [mem_insert,mem_singleton,change_rev H a _ Q q]
      grind only
    intro x h
    simp only [mem_insert,mem_singleton,not_or] at h
    have := e.toFrame.cover x
    simp only [change_rev H a _ Q q]
    grind only
  have hn (x) (h : x ∉ layer H a) : a ≠ x ∧ A ≠ x := by
    simp only [e.base.eq,mem_insert,mem_singleton,not_or] at h
    exact ⟨Ne.symm h.1,Ne.symm h.2⟩
  obtain ⟨ai,Ai⟩ := hn i e.toFrame.out
  obtain ⟨aj,Aj⟩ := hn j e.toFrame.swap.out
  obtain ⟨ak,Ak⟩ := hn k e.toFrame.flip.out
  have hu := low_sum7 e.base.mat.transpose Q q e.qQ.symm
  rw [hg,sum_insert (by simp [e.base.pair,ai,aj,ak]),sum_insert (by simp [Ai,Aj,Ak]),
    sum_insert (by simp [e.ij,e.ik]),sum_pair e.jk] at hu
  obtain ⟨h₁,h₂,h₃⟩ := e.ratios
  apply cnz7 e.base.mat.transpose q Q k
  linear_combination hu - h₁ - h₂ - h₃



private lemma Frame.reorder (e : Frame H a A i j k l m) : Frame H a A i k j l m :=
  ⟨e.base,fun t => by have := e.cov t; grind only,e.ik,e.ij,e.il,e.im,e.jk.symm,e.kl,e.km,
    e.jl,e.jm,e.lm⟩

private lemma Tie.only (e : Tie H a A i j k l m q Q)
    (hs : change7 H a j s q < change7 H a i s q)
    (hl : change7 H a l s q < change7 H a i s q)
    (hm : change7 H a m s q < change7 H a i s q) :
    change7 H a k s q = change7 H a i s q ∧ wt Hᵀ Q = wt Hᵀ q ∧
    code7 Hᵀ q Q k = code7 Hᵀ q Q i := by
  have h₁ : 0 < change7 H a i s q := lt_of_le_of_lt (sub_nonneg.mpr (e.bot s j)) hs
  have h₂ := e.toFrame.rep s q
  have hk : change7 H a k s q = change7 H a i s q := by
    unfold Rep at h₂
    grind only
  have he : wt Hᵀ Q = wt Hᵀ q := by
    by_contra he
    have hi := e.zero.1
    have h₃ := e.positive he
    have h₄ := (e.toFrame.rep s Q).1
    simp only [change_sub H a _ Q q s] at h₄
    have hj : 0 ≤ change7 H a j Q q := sub_nonneg.mpr (e.bot Q j)
    have h₅ : 0 ≤ change7 H a l Q q := sub_nonneg.mpr (e.bot Q l)
    have h₆ : 0 ≤ change7 H a m Q q := sub_nonneg.mpr (e.bot Q m)
    grind only
  have h₃ := pair_neg e.base.mat e.ik (e.toFrame.reorder.peak h₁ hk hs hl hm)
  have h₄ := pair_neg e.base.mat e.ik (e.toFrame.reorder.peak (p:=s) (q:=Q)
    (by rw [← change_col he]; exact h₁) (by simp only [← change_col he,hk])
    (by simp only [← change_col he]; exact hs) (by simp only [← change_col he]; exact hl)
    (by simp only [← change_col he]; exact hm))
  have hc := cross_codes e.base.mat i k q Q
  rw [h₃,h₄,div_self (neg_ne_zero.mpr (cnz7 e.base.mat _ _ _)),div_eq_iff
    (cnz7 e.base.mat.transpose _ _ _),one_mul] at hc
  exact ⟨hk,he,hc⟩

private lemma neg_col :
    wt (invertEntries H)ᵀ P = wt (invertEntries H)ᵀ p ↔ wt Hᵀ P = wt Hᵀ p := by
  simp only [funext_iff,wt_transpose,wt_neg,neg_inj]

private lemma DoubleMax.pick (e : DoubleMax H a A i j k l m p q P Q)
    (hn : wt Hᵀ P ≠ wt Hᵀ p) (hs : s ∉ ({q,Q,p,P} : Finset _)) :
    wt Hᵀ Q = wt Hᵀ q ∧ ∃ x ∈ ({k,l,m} : Finset _),
      code7 Hᵀ q Q x = code7 Hᵀ q Q i ∧ change7 H a x s q = change7 H a i s q := by
  have hn := mt neg_col.mp hn
  have hi := e.split s hs
  have hv := e.inv.split s (by simp only [mem_insert,mem_singleton] at hs ⊢; tauto)
  have aux (x) (hx : change7 H a x p q < change7 H a i p q)
      (hh : change7 H a i s q ≤ change7 H a x s q) :
      change7 (invertEntries H) a x s p < change7 (invertEntries H) a j s p := by
    rw [change_neg,change_neg,change_sub H a x s q p,change_sub H a j s q p,e.eq]
    linarith
  have bk := aux k e.strict
  have bl := aux l (e.lk.trans_lt e.strict)
  have bm := aux m (e.ml.trans_lt (e.lk.trans_lt e.strict))
  rcases lt_or_ge (change7 H a k s q) (change7 H a i s q) with hk|hk
  · rcases lt_or_ge (change7 H a l s q) (change7 H a i s q) with hl|hl
    · obtain ⟨hm,he,hu⟩ := e.tie.rot.rot.only hi hk hl
      exact ⟨he,m,by simp,hu,hm⟩
    rcases lt_or_ge (change7 H a m s q) (change7 H a i s q) with hm|hm
    · obtain ⟨hl,he,hu⟩ := e.tie.rot.only hi hm hk
      exact ⟨he,l,by simp,hu,hl⟩
    exact (hn (e.inv.tie.only hv (bl hl) (bm hm)).2.1).elim
  have hl : change7 H a l s q < change7 H a i s q :=
    lt_of_not_ge fun hl => hn (e.inv.tie.rot.rot.only hv (bk hk) (bl hl)).2.1
  have hm : change7 H a m s q < change7 H a i s q :=
    lt_of_not_ge fun hm => hn (e.inv.tie.rot.only hv (bm hm) (bk hk)).2.1
  obtain ⟨hh,he,hu⟩ := e.tie.only hi hl hm
  exact ⟨he,k,by simp,hu,hh⟩



private lemma Span.one_pair (e : Span H a A p q) (h₁ : u ≠ Q)
    (h₂ : wt Hᵀ Q = wt Hᵀ u) (h₃ : r ≠ s) (h₄ : wt Hᵀ s = wt Hᵀ r) :
    wt Hᵀ r = wt Hᵀ u := by
  by_contra hn
  have aux (x y) (h : x ≠ y) (he : wt Hᵀ y = wt Hᵀ x) : layer Hᵀ x = {x,y} := by
    symm
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff,mem_layer,he]
    rw [card_eq_two.mpr ⟨x,y,h,rfl⟩]
    exact e.small x
  have w : TwoPairs Hᵀ r s u Q :=
    ⟨e.mat.transpose,aux _ _ h₃ h₄,aux _ _ h₁ h₂,h₃,h₁,hn⟩
  have hc := e.many
  rw [w.rest_image] at hc
  have hh := (card_image_le (s:=rest7 r s u Q) (f:=wt Hᵀ)).trans_eq w.rest
  omega

private lemma DoubleMax.top (e : DoubleMax H a A i j k l m p q P Q) :
    wt Hᵀ P = wt Hᵀ p := by
  by_contra hn
  have h₁ := e.sep q (by simp)
  have h₂ := e.sep Q (by simp)
  have hc := card_eq_four.mpr ⟨q,Q,p,P,e.qQ,h₁ _ (by simp : p ∈ _),h₁ _ (by simp : P ∈ _),
    h₂ _ (by simp : p ∈ _),h₂ _ (by simp : P ∈ _),e.pP,(rfl : ({q,Q,p,P} : Finset _) = _)⟩
  obtain ⟨s,hs⟩ := card_pos.mp (show 0 < ({q,Q,p,P} : Finset _)ᶜ.card by rw [card_compl,hc,ZMod.card]; decide)
  obtain ⟨he,x,hx,hj,-⟩ := e.pick hn (mem_compl.mp hs)
  have ht (r) (hr : r ∉ ({q,Q,p,P} : Finset _)) : change7 H a x r q = change7 H a i r q := by
    obtain ⟨-,y,hy,hy',ht⟩ := e.pick hn hr
    have hkl := e.tie.distinct he
    have hlm := e.tie.rot.distinct he
    have hmk := e.tie.rot.rot.distinct he
    simp only [mem_insert,mem_singleton] at hx hy
    have hw : x = y := by grind only
    rwa [hw]
  have hu : change7 H a x p q ≤ change7 H a k p q := by
    have := e.lk
    have := e.ml
    simp only [mem_insert,mem_singleton] at hx
    grind only
  have hv : 0 < change7 H a x p P := by
    rw [← change_neg]
    have hn := mt neg_col.mp hn
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact e.inv.tie.positive hn
    · exact e.inv.tie.rot.positive hn
    exact e.inv.tie.rot.rot.positive hn
  have hi : change7 H a i p P = 0 := by
    rw [← change_neg,← e.span.inv.floor,floor_neg,e.high]
    simp
  have hq : change7 H a x Q q = change7 H a i Q q := by
    rw [change_rev H a x q Q,change_rev H a i q Q,← change_col he,← change_col he]
    simp [change7]
  have h₃ := e.strict
  obtain ⟨u,hu',hh⟩ := wt_extreme e.base.mat.transpose q P i x
  simp only [wt_transpose] at hh
  have ha : gap H i x P ≤ gap H i x u := by unfold gap; linarith
  have hb : gap H i x p < gap H i x P := by
    simp only [change7,gap] at hi hv ⊢
    linarith
  have hd : gap H i x q < gap H i x p := by
    simp only [change7,gap] at hu h₃ ⊢
    linarith
  have hw : gap H i x Q = gap H i x q := by
    simp only [change7,gap] at hq ⊢
    linarith
  have hz : u ∉ ({q,Q,p,P} : Finset _) := by
    simp only [mem_insert,mem_singleton]
    grind only
  have hh' := ht u hz
  simp only [change7,gap] at hh' ha hb hd
  linarith

private lemma DoubleMax.impossible (e : DoubleMax H a A i j k l m p q P Q) : False :=
  e.span.apart (e.span.one_pair e.qQ (neg_col.mp e.inv.top) e.pP e.top)

private lemma Box.three (e : Box H a A i j k l m p q) :
    change7 H a k p q = change7 H a i p q := by
  refine e.ki.eq_or_lt.resolve_right fun h => ?_
  obtain ⟨P,Q,f|f⟩ := e.double h <;> exact f.impossible



private noncomputable def cut (H : Matrix (ZMod 7) (ZMod 7) ℂ) (a q s i : ZMod 7) : k7 :=
  if change7 H a i s q = 0 then code7 Hᵀ q s i else 0

private lemma cut_self (h : CHad H) (a q i) : cut H a q q i = 1 := by
  simp [cut,change7,code7,lnz7 h.transpose]

private lemma cut_nz (h : CHad H) :
    cut H a q s i ≠ 0 ↔ change7 H a i s q = 0 := by
  by_cases he : change7 H a i s q = 0 <;> simp [cut,he,cnz7 h.transpose]

private lemma Span.ortho (e : Span H a A p q) {G : Finset (ZMod 7)} {d : ℝ} (hd : 0 < d)
    (hg : ∀ i ∈ G, change7 H a i p q = d) (ho : ∀ i ∉ G, change7 H a i p q < d)
    (s t) :
    ∑ i ∈ G, code7 Hᵀ p q i * cut H a q s i * cut (invertEntries H) a p t i = 0 := by
  classical
  let S := G.filter fun i => change7 H a i s q = 0 ∧ change7 H a i p t = 0
  have h₁ : ∑ i ∈ G, code7 Hᵀ p q i * cut H a q s i * cut (invertEntries H) a p t i =
      ∑ i ∈ S, code7 Hᵀ t s i := by
    unfold S
    rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    have hneg (i) : code7 (invertEntries H)ᵀ p t i = (code7 Hᵀ p t i)⁻¹ :=
      code7_neg (H:=Hᵀ) p t i
    simp only [cut,change_neg,hneg]
    by_cases hs : change7 H a i s q = 0
    · by_cases ht : change7 H a i p t = 0
      · simp only [hs,ht,ite_true,and_self]
        unfold code7
        field_simp [lnz7 e.mat.transpose]
      simp [hs,ht]
    simp [hs]
  rw [h₁]
  rcases S.eq_empty_or_nonempty with hs|hs
  · simp [hs]
  have hval (x) (hx : x ∈ S) : change7 H a x t s = d := by
    obtain ⟨h,hs',ht'⟩ := mem_filter.mp hx
    have hh := hg _ h
    unfold change7 at *
    linarith
  obtain ⟨x,hx⟩ := hs
  have hv := hval x hx
  have hne : s ≠ t := by
    rintro rfl
    simp [change7] at hv
    exact hd.ne hv
  have he : floorSet Hᵀ s t = S := by
    apply floor_peak (a:=a) (i:=x) ⟨x,hx⟩ (fun u hu => (hval u hu).trans hv.symm)
    intro u hu
    rw [hv]
    have h₁ := e.bot s u
    have h₂ := e.top t u
    by_cases he : u ∈ G
    · have hh := hg u he
      by_contra! ht
      apply hu
      refine mem_filter.mpr ⟨he,?_⟩
      unfold change7 at ht hh ⊢
      constructor <;> linarith
    exact (sub_le_sub h₂ h₁).trans_lt (ho _ he)
  rw [← he]
  exact low_sum7 e.mat.transpose s t hne

private lemma three_ortho {b c d x y z u v w : k7}
    (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (h : b + (c + d) = 0)
    (hx : b*x + (c*y + d*z) = 0) (hy : b*u + (c*v + d*w) = 0)
    (hz : b*x*u + (c*y*v + d*z*w) = 0) : (x = y ∧ y = z) ∨ (u = v ∧ v = w) := by
  have hh : x - y = 0 ∨ u - v = 0 := by
    apply mul_eq_zero.mp
    apply mul_left_cancel₀ (mul_ne_zero hb hc)
    linear_combination (b+c)*hz - (b*x+c*y)*hy + d*w*hx - d*z*w*h
  rcases hh with h₁|h₁
  · have e := sub_eq_zero.mp h₁
    refine .inl ⟨e,sub_eq_zero.mp (mul_left_cancel₀ hd ?_)⟩
    rw [e] at hx
    linear_combination y*h - hx
  have e := sub_eq_zero.mp h₁
  refine .inr ⟨e,sub_eq_zero.mp (mul_left_cancel₀ hd ?_)⟩
  rw [e] at hy
  linear_combination v*h - hy

private def Uniform (H : Matrix (ZMod 7) (ZMod 7) ℂ) (a q i j k : ZMod 7) : Prop :=
  ∀ s, cut H a q s i = cut H a q s j ∧ cut H a q s j = cut H a q s k

private lemma Box.uniform (e : Box H a A i j k l m p q)
    (hl : change7 H a l p q < change7 H a i p q) :
    Uniform H a q i j k ∨ Uniform (invertEntries H) a p i j k := by
  have hh := e.span.pos e.toFrame.out
  have h := e.span.ortho (G:={i,j,k}) hh (by simp [e.eq,e.three]) (by
    intro x hx
    simp only [mem_insert,mem_singleton,not_or] at hx
    by_cases he : x ∈ layer H a
    · rw [change_zero ((mem_layer _ _).mp he)]
      exact hh
    have := (e.cov _).mp he
    have := e.ml
    grind only)
  simp only [sum_insert (by simp [e.ij,e.ik] : i ∉ ({j,k} : Finset _)),sum_pair e.jk] at h
  have hn := cnz7 e.base.mat.transpose p q
  have h₁ := h q p
  simp only [cut_self e.base.mat,cut_self e.span.inv.mat,mul_one] at h₁
  apply or_iff_not_imp_left.mpr
  intro hnot
  unfold Uniform at hnot
  push Not at hnot
  obtain ⟨s,hs⟩ := hnot
  intro t
  have h₂ := h s p
  have h₃ := h q t
  simp only [cut_self e.base.mat,cut_self e.span.inv.mat,mul_one] at h₂ h₃
  exact (three_ortho (hn _) (hn _) (hn _) h₁ h₂ h₃ (h s t)).resolve_left
    (fun he => hs he.1 he.2)



private structure Triple (H : Matrix (ZMod 7) (ZMod 7) ℂ)
    (a A i j k l m p q : ZMod 7) : Prop extends Box H a A i j k l m p q where
  low : Uniform H a q i j k
  strict : change7 H a l p q < change7 H a i p q

private lemma Triple.all (e : Triple H a A i j k l m p q) (s) :
    (s ∈ floorSet H i a ↔ change7 H a i s q = 0) ∧
    (s ∈ floorSet H i a ↔ change7 H a j s q = 0) ∧
    (s ∈ floorSet H i a ↔ change7 H a k s q = 0) := by
  obtain ⟨h₁,h₂⟩ := e.low s
  simp only [e.span.floor,← cut_nz e.base.mat,h₁,h₂,and_self,iff_self]

private lemma Triple.leads (e : Triple H a A i j k l m p q) (hs : s ∈ floorSet H i a) :
    code7 Hᵀ q s i = code7 Hᵀ q s j ∧ code7 Hᵀ q s j = code7 Hᵀ q s k := by
  obtain ⟨h₁,h₂,h₃⟩ := e.all s
  simpa only [cut,h₁.mp hs,h₂.mp hs,h₃.mp hs,ite_true] using e.low s

private lemma Triple.inQ (e : Triple H a A i j k l m p q) : q ∈ floorSet H i a :=
  floor_mem.mpr fun s => e.span.bot s i

private lemma Triple.delta (e : Triple H a A i j k l m p q)
    (hs : s ∈ floorSet H i a) (ht : t ∈ floorSet H i a) :
    change7 H a i s t = 0 ∧ change7 H a j s t = 0 ∧ change7 H a k s t = 0 ∧
    change7 H a l s t = change7 H a m s t := by
  obtain ⟨h₁,h₂,h₃⟩ := e.all s
  obtain ⟨h₄,h₅,h₆⟩ := e.all t
  have hi : change7 H a i s t = 0 := by rw [change_sub H a _ t q s,h₁.mp hs,h₄.mp ht,sub_self]
  have hj : change7 H a j s t = 0 := by rw [change_sub H a _ t q s,h₂.mp hs,h₅.mp ht,sub_self]
  have hk : change7 H a k s t = 0 := by rw [change_sub H a _ t q s,h₃.mp hs,h₆.mp ht,sub_self]
  have hh := e.toFrame.rep s t
  refine ⟨hi,hj,hk,?_⟩
  unfold Rep at hh
  grind only

private lemma Triple.pair (e : Triple H a A i j k l m p q)
    (hs : s ∈ floorSet H i a) (ht : t ∈ floorSet H i a) (hn : wt Hᵀ s ≠ wt Hᵀ t) :
    code7 H l m t = -code7 H l m s := by
  obtain ⟨hi,hj,hk,hl⟩ := e.delta hs ht
  apply e.toFrame.rotK.flip.opposed
  have hh : change7 H a l s t ≠ 0 :=
    fun h => hn (e.toFrame.change_eq hi hj hk h (hl.symm.trans h))
  unfold Duo
  grind only

private lemma Triple.sides (e : Triple H a A i j k l m p q) (hr : r ∈ floorSet H i a)
    (hn : wt Hᵀ r ≠ wt Hᵀ q) (hs : s ∈ floorSet H i a) :
    wt Hᵀ s = wt Hᵀ q ∨ wt Hᵀ s = wt Hᵀ r := by
  by_contra! hh
  apply mul_ne_zero ne_two_k7 (cnz7 e.base.mat l m r)
  linear_combination e.pair hr e.inQ hn + e.pair hs hr hh.2 - e.pair hs e.inQ hh.1

private noncomputable def rel (H : Matrix (ZMod 7) (ZMod 7) ℂ) (i s r x : ZMod 7) :=
  code7 Hᵀ s r x / code7 Hᵀ s r i

private lemma rel_trans (h : CHad H) (i x q s r) :
    rel H i s r x = rel H i q r x / rel H i q s x := by
  simp only [rel,cross_codes h]
  field_simp [cnz7 h]

private lemma rel_self (h : CHad H) (i s r) : rel H i s r i = 1 :=
  div_self (cnz7 h.transpose _ _ _)

private lemma rel_same (h : CHad H) (i s x) : rel H i s s x = 1 := by
  rw [rel,cross_codes h,div_self (cnz7 h i x s)]

private lemma rel_swap (h : CHad H) (i s r x) : rel H i r s x = (rel H i s r x)⁻¹ := by
  rw [rel,rel,cross_codes h,cross_codes h,inv_div]

private lemma Triple.same (e : Triple H a A i j k l m p q)
    (hs : s ∈ floorSet H i a) (hr : r ∈ floorSet H i a) :
    rel H i s r j = 1 ∧ rel H i s r k = 1 := by
  have aux (x) (hx : x ∈ floorSet H i a) :
      rel H i q x j = 1 ∧ rel H i q x k = 1 := by
    obtain ⟨h₁,h₂⟩ := e.leads hx
    simp only [rel,← h₂,← h₁,div_self (cnz7 e.base.mat.transpose q x i),and_self]
  rw [rel_trans e.base.mat i j q,rel_trans e.base.mat i k q,(aux s hs).1,(aux s hs).2,
    (aux r hr).1,(aux r hr).2,div_one]
  trivial

private lemma Triple.row_sum (e : Triple H a A i j k l m p q) (r) :
    ∑ s ∈ floorSet H i a, (rel H i s r a + rel H i s r A) = 0 := by
  have aux (x) (he : wt H x = wt H a) :
      ∑ s ∈ floorSet H i a, rel H i s r x = 0 := by
    have hh := low_sum7 e.base.mat i x fun h =>
      e.toFrame.out ((mem_layer _ _).mpr ((congrArg (wt H) h).trans he))
    have hh' : floorSet H i x = floorSet H i a := by simp [floorSet,gap,he]
    rw [hh'] at hh
    have hu (s) : rel H i s r x = code7 H i x r * code7 H x i s := by
      rw [rel,cross_codes e.base.mat,div_eq_mul_inv]
      simp only [code7,inv_div]
    simp_rw [hu,← mul_sum,hh,mul_zero]
  rw [sum_add_distrib,aux a rfl,aux A e.base.row,add_zero]



private lemma Frame.away (e : Frame H a A i j k l m) : a ≠ i ∧ A ≠ i := by
  have h := e.out
  simp only [e.base.eq,mem_insert,mem_singleton,not_or] at h
  exact ⟨Ne.symm h.1,Ne.symm h.2⟩

private lemma Frame.five (e : Frame H a A i j k l m)
    (hi : change7 H a i r s = 0) (hj : change7 H a j r s = 0)
    (hk : change7 H a k r s = 0) (hl : 0 < change7 H a l r s)
    (hm : 0 < change7 H a m r s) : floorSet Hᵀ r s = {a,A,i,j,k} := by
  have h₁ := change_zero (H:=H) (a:=a) (i:=a) rfl r s
  have h₂ := change_zero e.base.row r s
  apply floor_peak (a:=a) (i:=i) (by simp)
  · simp only [mem_insert,mem_singleton,change_rev H a _ r s]
    grind only
  intro x h
  simp only [mem_insert,mem_singleton,not_or] at h
  have := e.cover x
  simp only [change_rev H a _ r s]
  grind only

private lemma rel_sum (h : CHad H) (hr : r ≠ s) (i) :
    ∑ x ∈ floorSet Hᵀ r s, rel H i s r x = 0 := by
  unfold rel
  rw [← sum_div,low_sum7 h.transpose _ _ hr,zero_div]

private lemma Triple.jump (e : Triple H a A i j k l m p q)
    (hr : r ∈ floorSet H i a) (hn : wt Hᵀ r ≠ wt Hᵀ q) (hs : s ∈ floorSet H i a)
    (he : wt Hᵀ s = wt Hᵀ q) : rel H i s r a + rel H i s r A = -3 := by
  obtain ⟨hi,hj,hk,hl⟩ := e.delta hr hs
  have hl' : 0 < change7 H a l r s := by
    have hh : 0 ≤ change7 H a l r s := by rw [← change_col he]; exact e.span.lo l r
    exact hh.lt_of_ne fun he' => hn ((e.toFrame.change_eq hi hj hk he'.symm
      (hl.symm.trans he'.symm)).trans he)
  have hu := rel_sum e.base.mat (s:=s) (r:=r)
    (fun e => hn ((congrArg (wt Hᵀ) e).trans he)) i
  obtain ⟨ai,Ai⟩ := e.toFrame.away
  obtain ⟨aj,Aj⟩ := e.toFrame.swap.away
  obtain ⟨ak,Ak⟩ := e.toFrame.flip.away
  rw [e.toFrame.five hi hj hk hl' (hl'.trans_eq hl),
    sum_insert (by simp [e.base.pair,ai,aj,ak]),sum_insert (by simp [Ai,Aj,Ak]),
    sum_insert (by simp [e.ij,e.ik]),sum_pair e.jk,rel_self e.base.mat,
    (e.same hs hr).1,(e.same hs hr).2] at hu
  linear_combination hu

private lemma Triple.second (e : Triple H a A i j k l m p q)
    (hr : r ∈ floorSet H i a) (hn : wt Hᵀ r ≠ wt Hᵀ q) :
    ∃ s ∈ floorSet H i a, s ≠ r ∧ wt Hᵀ s = wt Hᵀ r := by
  by_contra! h
  let S := (floorSet H i a).erase r
  have hs (s) (he : s ∈ S) : wt Hᵀ s = wt Hᵀ q := by
    obtain ⟨hs,hm⟩ := mem_erase.mp he
    exact (e.sides hr hn hm).resolve_right (h s hm hs)
  have hc := (card_le_card (show S ⊆ layer Hᵀ q from fun s h =>
    (mem_layer _ _).mpr (hs s h))).trans (e.base.small q)
  have hp : 0 < S.card := card_pos.mpr ⟨q,mem_erase.mpr
    ⟨fun h => hn (congrArg (wt Hᵀ) h.symm),e.inQ⟩⟩
  have ht : ∑ s ∈ S, (rel H i s r a + rel H i s r A) = ∑ _s ∈ S, (-3:k7) :=
    sum_congr rfl fun s he => e.jump hr hn (mem_erase.mp he).2 (hs s he)
  have hh := e.row_sum r
  rw [← insert_erase hr,sum_insert (notMem_erase _ _),ht,rel_same e.base.mat,
    rel_same e.base.mat,sum_const,nsmul_eq_mul] at hh
  rcases (show S.card = 1 ∨ S.card = 2 by omega) with hd|hd
  · rw [hd,Nat.cast_one] at hh
    apply one_ne_zero (α:=k7)
    linear_combination -hh
  rw [hd,Nat.cast_ofNat] at hh
  apply mul_ne_zero ne_two_k7 ne_two_k7
  linear_combination -hh

private lemma Triple.copies (e : Triple H a A i j k l m p q)
    (hr : r ∈ floorSet H i a) (hn : wt Hᵀ r ≠ wt Hᵀ q)
    (hs : s ∈ floorSet H i a) (hne : s ≠ r) (he : wt Hᵀ s = wt Hᵀ r) :
    floorSet H i a = {q,r,s} := by
  have hu : layer Hᵀ r = {r,s} := by
    symm
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff,mem_layer,he]
    rw [card_eq_two.mpr ⟨r,s,hne.symm,rfl⟩]
    exact e.base.small r
  ext x
  simp only [mem_insert,mem_singleton]
  constructor
  · intro h
    rcases e.sides hr hn h with hq|ht
    · exact .inl (Classical.byContradiction fun hh =>
        hn (e.span.one_pair (Ne.symm hh) hq hne.symm he))
    right
    have : x ∈ layer Hᵀ r := (mem_layer _ _).mpr ht
    simpa only [hu,mem_insert,mem_singleton] using this
  rintro (rfl|rfl|rfl)
  · exact e.inQ
  · exact hr
  exact hs



private lemma Triple.high_ratio (e : Triple H a A i j k l m p q)
    (hr : r ∈ floorSet H i a) (hn : wt Hᵀ r ≠ wt Hᵀ q)
    (hs : s ∈ floorSet H i a) (hne : s ≠ r) (he : wt Hᵀ s = wt Hᵀ r) :
    rel H i s r l = -2 := by
  have ht := e.row_sum r
  have hq : q ≠ r := fun h => hn (congrArg (wt Hᵀ) h.symm)
  have hz : q ≠ s := fun h => hn (he.symm.trans (congrArg (wt Hᵀ) h.symm))
  rw [e.copies hr hn hs hne he,sum_insert (by simp [hq,hz]),sum_pair hne.symm,
    e.jump hr hn e.inQ rfl,rel_same e.base.mat,rel_same e.base.mat] at ht
  have hh := rel_sum e.base.mat hne.symm i
  have hu : floorSet Hᵀ r s = univ := by ext t; simp [floor_mem,gap,he]
  rw [hu] at hh
  have hv := e.toFrame.sum _ hh
  have hw : rel H i s r m = rel H i s r l := by
    have hx := e.pair hr e.inQ hn
    have hy := e.pair hs e.inQ (by rwa [he])
    have ha : code7 H l m r = code7 H l m s := neg_injective (hx.symm.trans hy)
    have hb := cross_codes e.base.mat l m s r
    rw [ha,div_self (cnz7 e.base.mat _ _ _),(div_eq_one_iff_eq
      (cnz7 e.base.mat.transpose _ _ _))] at hb
    rw [rel,rel,hb]
  rw [rel_self e.base.mat,(e.same hs hr).1,(e.same hs hr).2,hw] at hv
  apply mul_left_cancel₀ ne_two_k7
  linear_combination hv - ht

private lemma Triple.bottom (e : Triple H a A i j k l m p q) :
    floorSet H i a = layer Hᵀ q := by
  ext r
  rw [mem_layer]
  refine ⟨fun hr => ?_,fun he => (e.span.floor i r).mpr ?_⟩
  · by_contra hn
    obtain ⟨s,hs,hne,he⟩ := e.second hr hn
    have hx := e.high_ratio hr hn hs hne he
    have hy := e.high_ratio hs (by rwa [he]) hr hne.symm he.symm
    rw [rel_swap e.base.mat,hx,inv_neg,neg_inj,inv_eq_iff_eq_inv] at hy
    have hh := congrArg (· * (2:k7)) hy
    rw [inv_mul_cancel₀ ne_two_k7] at hh
    apply ne_three_k7
    linear_combination hh
  rw [change_rev H a i q r,← change_col he]
  simp [change7]

private lemma Span.lone (e : Span H a A p q)
    (hs : ∀ x ∉ layer H a, 0 < change7 H a x s q) :
    code7 H a A s = -code7 H a A q := by
  apply pair_neg e.mat e.pair
  apply floor_peak (a:=a) (i:=a) (by simp)
  · have h := change_zero e.toBase.row q s
    simp [h,change_zero (H:=H) (a:=a) (i:=a) rfl]
  intro t ht
  rw [change_rev H a _ s q,change_zero (H:=H) (a:=a) (i:=a) rfl]
  exact neg_neg_iff_pos.mpr (hs t (by rw [e.toBase.eq]; exact ht))

private def Mixed (H : Matrix (ZMod 7) (ZMod 7) ℂ) (a A q s : ZMod 7) : Prop :=
  (code7 H a A s)^2 ≠ (code7 H a A q)^2

private lemma Span.mixed (e : Span H a A p q) :
    ∃ r s, r ≠ s ∧ Mixed H a A q r ∧ Mixed H a A q s := by
  have hp := e.lone (s:=p) fun _ hx => e.pos hx
  obtain ⟨h₁,h₂⟩ := codes_sum e.mat e.pair e.toBase.row.symm
  have hh (x) : ∃ s, s ≠ x ∧ Mixed H a A q s := by
    by_contra! hn
    exact six_signs _ (cnz7 e.mat a A) h₁ h₂ hp (e:=x)
      (fun t ht => not_ne_iff.mp (hn t ht))
  obtain ⟨r,-,hr⟩ := hh 0
  obtain ⟨s,hs,he⟩ := hh r
  exact ⟨r,s,hs.symm,hr,he⟩

private lemma Span.mix_inv (e : Span H a A p q) (hs : Mixed H a A q s) :
    Mixed (invertEntries H) a A p s := by
  have hp := e.lone (s:=p) fun _ hx => e.pos hx
  simp only [Mixed,code7_neg,hp,inv_neg,neg_sq,inv_pow,ne_eq,_root_.inv_inj]
  exact hs

private lemma Span.touches (e : Span H a A p q) (hs : Mixed H a A q s) :
    ∃ x ∉ layer H a, change7 H a x s q = 0 := by
  by_contra! hn
  have hh := e.lone (s:=s) fun x hx => (e.lo x s).lt_of_ne (hn x hx).symm
  exact hs (by rw [hh,neg_sq])



private lemma Span.color (e : Span H a A p q) (he : wt Hᵀ s = wt Hᵀ q) :
    code7 H a A s = code7 H a A q := by
  have hh : code7 H a A p = -code7 H a A s := by
    apply pair_neg e.mat e.pair
    apply floor_peak (a:=a) (i:=a) (by simp)
    · have h := change_zero e.toBase.row s p
      simp [h,change_zero (H:=H) (a:=a) (i:=a) rfl]
    intro x hx
    rw [change_rev H a _ p s,change_zero (H:=H) (a:=a) (i:=a) rfl,← change_col he]
    exact neg_neg_iff_pos.mpr (e.pos (by rw [e.toBase.eq]; exact hx))
  exact neg_injective (hh.symm.trans (e.lone (s:=p) fun _ hx => e.pos hx))

private lemma Span.out (e : Span H a A p q) (hs : Mixed H a A q s) :
    wt Hᵀ s ≠ wt Hᵀ q := fun he => hs (by rw [e.color he])

private lemma Frame.one_touch (e : Frame H a A i j k l m)
    (he : wt Hᵀ Q = wt Hᵀ q) (ha : code7 Hᵀ q Q A = code7 Hᵀ q Q a)
    (hi : change7 H a i s q = 0) (hj : 0 < change7 H a j s q)
    (hk : 0 < change7 H a k s q) (hl : 0 < change7 H a l s q)
    (hm : 0 < change7 H a m s q) : code7 Hᵀ q Q i = code7 Hᵀ q Q a := by
  have aux (r) (hr : wt Hᵀ r = wt Hᵀ q) : 1 + (rel H a r s A + rel H a r s i) = 0 := by
    have hu := rel_sum e.base.mat (s:=r) (r:=s)
      (fun h => hj.ne' (by rw [h,change_col hr]; simp [change7])) a
    have hv : floorSet Hᵀ s r = {a,A,i} := by
      have h₁ := change_zero (H:=H) (a:=a) (i:=a) rfl s q
      have h₂ := change_zero e.base.row s q
      apply floor_peak (a:=a) (i:=i) (by simp)
      · simp only [mem_insert,mem_singleton,change_rev H a _ s r,← change_col hr]
        grind only
      intro x h
      simp only [mem_insert,mem_singleton,not_or] at h
      have := e.cover x
      simp only [change_rev H a _ s r,← change_col hr]
      grind only
    obtain ⟨ai,Ai⟩ := e.away
    rw [hv,sum_insert (by simp [e.base.pair,ai]),sum_pair Ai,rel_self e.base.mat] at hu
    exact hu
  have h₁ := aux q rfl
  have h₂ := aux Q he
  have h₃ : rel H a q Q A = 1 := by rw [rel,ha,div_self (cnz7 e.base.mat.transpose _ _ _)]
  rw [rel_trans e.base.mat a A q,rel_trans e.base.mat a i q,h₃,div_one] at h₂
  have h₄ : rel H a q s i / rel H a q Q i = rel H a q s i := by linear_combination h₂ - h₁
  have nz (r) : rel H a q r i ≠ 0 := div_ne_zero (cnz7 e.base.mat.transpose _ _ _)
    (cnz7 e.base.mat.transpose _ _ _)
  rw [div_eq_iff (nz Q)] at h₄
  have h₅ := mul_left_cancel₀ (nz s) (h₄.symm.trans (mul_one _).symm)
  exact (div_eq_one_iff_eq (cnz7 e.base.mat.transpose q Q a)).mp h₅

private lemma Triple.exterior (e : Triple H a A i j k l m p q) (hs : Mixed H a A q s) :
    0 < change7 H a i s q ∧ 0 < change7 H a j s q ∧ 0 < change7 H a k s q := by
  have hn : s ∉ floorSet H i a := by rw [e.bottom,mem_layer]; exact e.span.out hs
  obtain ⟨hi,hj,hk⟩ := e.all s
  exact ⟨(e.span.lo _ _).lt_of_ne fun h => hn (hi.mpr h.symm),
    (e.span.lo _ _).lt_of_ne fun h => hn (hj.mpr h.symm),
    (e.span.lo _ _).lt_of_ne fun h => hn (hk.mpr h.symm)⟩

private lemma Triple.zeros (e : Triple H a A i j k l m p q) (hs : Mixed H a A q s) :
    change7 H a l s q = 0 ∧ change7 H a m s q = 0 := by
  obtain ⟨hi,hj,hk⟩ := e.exterior hs
  obtain ⟨x,hx,hu⟩ := e.span.touches hs
  have hc := (e.cov _).mp hx
  obtain ⟨Q,hQ,hE⟩ := e.base.twins e.bottom
  have he := (mem_layer _ _).mp (show Q ∈ layer Hᵀ q by rw [hE]; simp)
  have hh : Q ∈ floorSet H i a := by rw [e.bottom,mem_layer]; exact he
  obtain ⟨h₄,h₅⟩ := e.leads hh
  obtain ⟨h₆,h₇⟩ := e.base.twin_signs hQ (e.bottom.trans hE)
  have hw := e.toFrame.sum _ (codes_sum e.base.mat.transpose hQ he.symm).1
  have hy : code7 Hᵀ q Q l + code7 Hᵀ q Q m = code7 Hᵀ q Q a := by
    rw [← h₅,← h₄,h₆,h₇] at hw
    linear_combination hw
  have hl := e.span.lo l s
  have hm := e.span.lo m s
  rcases hl.eq_or_lt with hl|hl
  · refine ⟨hl.symm,?_⟩
    by_contra hn
    have ht := e.toFrame.rotK.flip.one_touch he h₇ hl.symm (hm.lt_of_ne (Ne.symm hn)) hi hj hk
    apply cnz7 e.base.mat.transpose q Q m
    linear_combination hy - ht
  have hm' : change7 H a m s q = 0 := by grind only
  have ht := e.toFrame.rotK.flip.swap.one_touch he h₇ hm' hl hi hj hk
  exfalso
  apply cnz7 e.base.mat.transpose q Q l
  linear_combination hy - ht



private def High3 (d x y z : ℝ) := (x = d ∧ y = d) ∨ (x = d ∧ z = d) ∨ (y = d ∧ z = d)

private lemma Triple.twice (e : Triple H a A i j k l m p q) (hs : Mixed H a A q s) :
    High3 (change7 H a i p q) (change7 H a i s q) (change7 H a j s q) (change7 H a k s q) := by
  obtain ⟨hl,hm⟩ := e.zeros hs
  obtain ⟨x,hx,hu⟩ := e.span.inv.touches (e.span.mix_inv hs)
  rw [layer_neg] at hx
  rw [change_neg,change_sub H a x s q p,sub_eq_zero] at hu
  have h₁ := (e.cov _).mp hx
  have h₂ := e.span.pos e.toFrame.rotK.flip.out
  have h₃ := e.span.pos e.toFrame.rotK.flip.swap.out
  have h₄ := e.eq
  have h₅ := e.toBox.three
  have h₆ := e.span.pos e.toFrame.out
  have ht : change7 H a i s q = change7 H a i p q ∨ change7 H a j s q = change7 H a i p q ∨
      change7 H a k s q = change7 H a i p q := by grind only
  have hi := e.span.hi i s
  have hj := e.span.hi j s
  have hk := e.span.hi k s
  have hv := e.toFrame.rep s q
  unfold Rep at hv
  unfold High3
  grind only

private lemma compatible3 {x y z x' y' z' d : ℝ}
    (hx : x ≤ d) (hy : y ≤ d) (hz : z ≤ d) (hx' : x' ≤ d) (hy' : y' ≤ d) (hz' : z' ≤ d)
    (h : High3 d x y z) (h' : High3 d x' y' z')
    (hr : Rep (x-x') (y-y') (z-z') 0 0) : x = x' ∧ y = y' ∧ z = z' := by
  unfold High3 at h h'
  unfold Rep at hr
  grind only

private lemma Triple.impossible (e : Triple H a A i j k l m p q) : False := by
  obtain ⟨r,s,hrs,hr,hs⟩ := e.span.mixed
  obtain ⟨hl,hm⟩ := e.zeros hr
  obtain ⟨hl',hm'⟩ := e.zeros hs
  have ht := e.toFrame.rep r s
  simp only [change_sub H a _ s q r,hl,hm,hl',hm',sub_self] at ht
  have aux (t) : change7 H a j t q ≤ change7 H a i p q ∧
      change7 H a k t q ≤ change7 H a i p q :=
    ⟨(e.span.hi j t).trans_eq e.eq,(e.span.hi k t).trans_eq e.toBox.three⟩
  obtain ⟨hi,hj,hk⟩ := compatible3 (e.span.hi i r) (aux r).1 (aux r).2
    (e.span.hi i s) (aux s).1 (aux s).2 (e.twice hr) (e.twice hs) ht
  have he : wt Hᵀ s = wt Hᵀ r := by
    symm
    apply e.toFrame.change_eq <;> simp only [change_sub H a _ s q r,hi,hj,hk,hl,hl',hm,hm',sub_self]
  obtain ⟨Q,hQ,hE⟩ := e.base.twins e.bottom
  exact e.span.out hr (e.span.one_pair hQ ((mem_layer _ _).mp (by rw [hE]; simp)) hrs he)

private lemma Box.four (e : Box H a A i j k l m p q) :
    change7 H a l p q = change7 H a i p q := by
  refine (e.lk.trans_eq e.three).eq_or_lt.resolve_right fun h => ?_
  rcases e.uniform h with hh|hh
  · exact Triple.impossible ⟨e,hh,h⟩
  exact Triple.impossible ⟨e.inv,hh,by simpa only [change_neg] using h⟩



private structure Range (H : Matrix (ZMod 7) (ZMod 7) ℂ) (a A p q : ZMod 7) (d : ℝ) :
    Prop extends Span H a A p q where
  posD : 0 < d
  bound : ∀ x, change7 H a x p q ≤ d

variable {D : ℝ}

private lemma Box.range (e : Box H a A i j k l m p q) :
    Range H a A p q (change7 H a i p q) := by
  have hp := e.span.pos e.toFrame.out
  refine ⟨e.span,hp,fun x => ?_⟩
  by_cases he : x ∈ layer H a
  · rw [change_zero ((mem_layer _ _).mp he)]
    exact hp.le
  have := (e.cov _).mp he
  have := e.eq
  have := e.ki
  have := e.lk
  have := e.ml
  grind only

private lemma Range.inv (e : Range H a A p q D) : Range (invertEntries H) a A q p D :=
  ⟨e.toSpan.inv,e.posD,fun x => by rw [change_neg]; exact e.bound x⟩

private lemma Range.le (e : Range H a A p q D) (x r s) : change7 H a x r s ≤ D :=
  (sub_le_sub (e.top r x) (e.bot s x)).trans (e.bound x)

variable {x : ZMod 7}

private lemma Range.outside (e : Range H a A p q D) (h : change7 H a x r s = D) :
    x ∉ layer H a :=
  fun he => e.posD.ne ((change_zero ((mem_layer _ _).mp he) r s).symm.trans h)

private lemma Range.extreme (e : Range H a A p q D) (h : change7 H a x p s = D) :
    change7 H a x p q = D ∧ change7 H a x s q = 0 := by
  have h₁ := e.toSpan.lo x s
  have h₂ := e.bound x
  rw [change_sub H a x s q p] at h
  constructor <;> linarith

private lemma Range.high (e : Range H a A p q D) (h : change7 H a x s q = D) :
    change7 H a x p q = D ∧ change7 H a x p s = 0 := by
  have h₁ := e.toSpan.hi x s
  have h₂ := e.bound x
  rw [change_sub H a x s q p]
  constructor <;> linarith

private lemma Range.two (e : Range H a A p q D) (h : change7 H a i s t = D) :
    ∃ j, i ≠ j ∧ change7 H a j s t = D := by
  obtain ⟨j,hj,hv⟩ := wt_extreme e.mat a i s t
  exact ⟨j,hj.symm,le_antisymm (e.le _ _ _) (h.ge.trans hv)⟩

private lemma Base.frame (b : Base H a A) (hi : i ∉ layer H a) (hj : j ∉ layer H a) (ij : i ≠ j) :
    ∃ k l m, Frame H a A i j k l m := by
  have hsub : ({i,j} : Finset _) ⊆ (layer H a)ᶜ :=
    insert_subset (mem_compl.mpr hi) (singleton_subset_iff.mpr (mem_compl.mpr hj))
  have hr : ((layer H a)ᶜ \ {i,j}).card = 3 := by
    rw [card_sdiff_of_subset hsub,b.card,card_eq_two.mpr ⟨i,j,ij,rfl⟩]
  obtain ⟨k,l,m,kl,km,lm,hd⟩ := card_eq_three.mp hr
  have aux (x) (hx : x ∈ ({k,l,m} : Finset _)) : i ≠ x ∧ j ≠ x := by
    rw [← hd] at hx
    have hh := (mem_sdiff.mp hx).2
    simp only [mem_insert,mem_singleton,not_or] at hh
    exact ⟨Ne.symm hh.1,Ne.symm hh.2⟩
  obtain ⟨ik,jk⟩ := aux k (by simp)
  obtain ⟨il,jl⟩ := aux l (by simp)
  obtain ⟨im,jm⟩ := aux m (by simp)
  refine ⟨k,l,m,b,?_,ij,ik,il,im,jk,jl,jm,kl,km,lm⟩
  intro t
  rw [← mem_compl,← sdiff_union_of_subset hsub,hd]
  simp only [mem_union,mem_insert,mem_singleton]
  grind only

private def Spread (d x y z : ℝ) : Prop :=
  (0 ≤ x ∧ x ≤ d) ∧ (0 ≤ y ∧ y ≤ d) ∧ (0 ≤ z ∧ z ≤ d) ∧
    (x = 0 ∨ y = 0 ∨ z = 0) ∧ (x = d ∨ y = d ∨ z = d)

set_option maxHeartbeats 700000 in
private lemma spread_unique {x y z x' y' z' d : ℝ} (hd : 0 < d)
    (h : Spread d x y z) (h' : Spread d x' y' z')
    (hr : Rep 0 0 (x-x') (y-y') (z-z')) : x = x' ∧ y = y' ∧ z = z' := by
  unfold Spread at h h'
  unfold Rep at hr
  grind only

private lemma Range.spread (e : Range H a A p q D) (o : Frame H a A i j k l m)
    (hi : change7 H a i s q = D) (hj : change7 H a j p s = D) :
    Spread D (change7 H a k s q) (change7 H a l s q) (change7 H a m s q) := by
  obtain ⟨u,hu,he⟩ := e.two hi
  obtain ⟨v,hv,hf⟩ := e.two hj
  have h₁ := (o.cov _).mp (e.outside he)
  have h₂ := (o.cov _).mp (e.outside hf)
  have h₃ := (e.extreme hf).2
  have h₄ := (e.extreme hj).2
  have h₅ := e.posD
  exact ⟨⟨e.toSpan.lo _ _,e.le _ _ _⟩,⟨e.toSpan.lo _ _,e.le _ _ _⟩,
    ⟨e.toSpan.lo _ _,e.le _ _ _⟩,by grind only,by grind only⟩

private lemma Range.identical (e : Range H a A p q D)
    (hi : change7 H a i s q = D) (hj : change7 H a j p s = D)
    (hi' : change7 H a i t q = D) (hj' : change7 H a j p t = D) :
    wt Hᵀ s = wt Hᵀ t := by
  have h₁ := (e.extreme hj).2
  have h₂ := (e.extreme hj').2
  have h₃ := e.posD
  obtain ⟨k,l,m,o⟩ := e.toBase.frame (e.outside hi) (e.outside hj) (by grind only)
  have hh := o.rep s t
  simp only [change_sub H a _ t q s,hi,hi',h₁,h₂,sub_self] at hh
  obtain ⟨hk,hl,hm⟩ := spread_unique e.posD (e.spread o hi hj) (e.spread o hi' hj') hh
  apply o.change_eq <;> simp only [change_sub H a _ t q s,hi,hi',h₁,h₂,hk,hl,hm,sub_self]



private noncomputable def lowCols (H : Matrix (ZMod 7) (ZMod 7) ℂ) (a p : ZMod 7) (D : ℝ) :=
  univ.filter fun s => ∃ i, change7 H a i p s = D

private noncomputable def upCols (H : Matrix (ZMod 7) (ZMod 7) ℂ) (a q : ZMod 7) (D : ℝ) :=
  univ.filter fun s => ∃ i, change7 H a i s q = D

private lemma low_mem : s ∈ lowCols H a p D ↔ ∃ i, change7 H a i p s = D := by
  simp [lowCols]

private lemma up_mem : s ∈ upCols H a q D ↔ ∃ i, change7 H a i s q = D := by
  simp [upCols]

private lemma low_inv : lowCols (invertEntries H) a q D = upCols H a q D := by
  ext t; simp only [low_mem,up_mem,change_neg]

private lemma up_inv : upCols (invertEntries H) a p D = lowCols H a p D := by
  ext t; simp only [low_mem,up_mem,change_neg]

private lemma Range.copy (e : Range H a A p q D)
    (hs : s ∈ lowCols H a p D ∩ upCols H a q D) :
    ∃ t, s ≠ t ∧ wt Hᵀ t = wt Hᵀ s := by
  obtain ⟨hl,hu⟩ := mem_inter.mp hs
  obtain ⟨i,hi⟩ := up_mem.mp hu
  obtain ⟨j,hj⟩ := low_mem.mp hl
  obtain ⟨t,ht,hv⟩ := wt_extreme e.mat.transpose q s i j
  simp only [wt_transpose] at hv
  have hx : change7 H a i s q - change7 H a j s q ≤
      change7 H a i t q - change7 H a j t q := by
    unfold change7 gap
    linarith
  rw [hi,(e.extreme hj).2] at hx
  have h₁ := e.le i t q
  have h₂ := e.toSpan.lo j t
  have h₃ := (e.extreme hj).1
  refine ⟨t,ht.symm,e.identical (s:=t) (i:=i) (j:=j) (by linarith) ?_ hi hj⟩
  rw [change_sub H a j t q p]
  linarith

private lemma Range.cross (e : Range H a A p q D)
    (hs : s ∈ lowCols H a p D ∩ upCols H a q D) :
    lowCols H a p D ∩ upCols H a q D = layer Hᵀ s := by
  obtain ⟨t,ht,he⟩ := e.copy hs
  ext r
  rw [mem_layer]
  constructor
  · intro hr
    obtain ⟨u,hu,hf⟩ := e.copy hr
    exact e.toSpan.one_pair ht he hu hf
  intro hr
  obtain ⟨hl,hu⟩ := mem_inter.mp hs
  obtain ⟨i,hi⟩ := up_mem.mp hu
  obtain ⟨j,hj⟩ := low_mem.mp hl
  refine mem_inter.mpr ⟨low_mem.mpr ⟨j,by rw [← change_col hr]; exact hj⟩,up_mem.mpr
    ⟨i,?_⟩⟩
  rw [change_rev H a i q r,← change_col hr,change_rev H a i s q,neg_neg,hi]

private lemma Range.shorter (e : Range H a A p q D)
    (hs : s ∈ lowCols H a p D ∩ upCols H a q D) :
    (lowCols H a p D).card ≤ 4 ∨ (upCols H a q D).card ≤ 4 := by
  have hh := card_union_add_card_inter (lowCols H a p D) (upCols H a q D)
  rw [e.cross hs] at hh
  have hu := card_le_univ (lowCols H a p D ∪ upCols H a q D)
  rw [ZMod.card] at hu
  have := e.small s
  omega

private lemma Range.rest (e : Range H a A p q D)
    (hi : change7 H a i s q = D) :
    floorSet H i a ⊆ lowCols H a p D \ layer Hᵀ s := by
  intro t ht
  have hx := (e.toSpan.floor _ _).mp ht
  apply mem_sdiff.mpr
  refine ⟨low_mem.mpr ⟨i,by rw [change_sub H a _ t q p,hx,(e.high hi).1,sub_zero]⟩,?_⟩
  intro he
  have he' := (mem_layer _ _).mp he
  rw [change_rev H a i q t,← change_col he',change_rev H a i s q,hi] at hx
  exact e.posD.ne (by linarith)

private lemma Range.rest_small (e : Range H a A p q D)
    (hs : s ∈ lowCols H a p D ∩ upCols H a q D) (hc : (lowCols H a p D).card ≤ 4) :
    (lowCols H a p D \ layer Hᵀ s).card ≤ 2 := by
  have hh : layer Hᵀ s ⊆ lowCols H a p D := by rw [← e.cross hs]; exact inter_subset_left
  obtain ⟨t,ht,he⟩ := e.copy hs
  have ha : 1 < (layer Hᵀ s).card :=
    one_lt_card.mpr ⟨s,(mem_layer _ _).mpr rfl,t,(mem_layer _ _).mpr he,ht⟩
  rw [card_sdiff_of_subset hh]
  omega



private lemma Range.rest_eq (e : Range H a A p q D)
    (hs : s ∈ lowCols H a p D ∩ upCols H a q D) (hc : (lowCols H a p D).card ≤ 4)
    (hi : change7 H a i s q = D) :
    floorSet H i a = lowCols H a p D \ layer Hᵀ s :=
  eq_of_subset_of_card_le (e.rest hi) ((e.rest_small hs hc).trans (floor_bound e.mat i a))

private lemma Range.no_cross_short (e : Range H a A p q D)
    (hs : s ∈ lowCols H a p D ∩ upCols H a q D) (hc : (lowCols H a p D).card ≤ 4) :
    False := by
  obtain ⟨t,st,ht⟩ := e.copy hs
  obtain ⟨i,hi⟩ := up_mem.mp (mem_inter.mp hs).2
  obtain ⟨j,ij,hj⟩ := e.two hi
  obtain ⟨k,l,m,o⟩ := e.toBase.frame (e.outside hi) (e.outside hj) ij
  obtain ⟨Q,qQ,hQ⟩ := second_floor e.mat q i a
  have hq : q ∈ floorSet H i a := floor_mem.mpr fun r => e.bot r i
  have hlow : floorSet H i a = {q,Q} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset hq (singleton_subset_iff.mpr hQ))
    rw [card_eq_two.mpr ⟨q,Q,qQ,rfl⟩,e.rest_eq hs hc hi]
    exact e.rest_small hs hc
  have htie : Tie H a A i j k l m q Q :=
    ⟨o,e.bot,qQ,hlow,(e.rest_eq hs hc hj).trans ((e.rest_eq hs hc hi).symm.trans hlow)⟩
  have hn : wt Hᵀ s ≠ wt Hᵀ q := fun he =>
    (mem_sdiff.mp (e.rest hi hq)).2 ((mem_layer _ _).mpr he.symm)
  have hn' : wt Hᵀ Q ≠ wt Hᵀ q := fun he => hn (e.toSpan.one_pair qQ he st ht)
  have aux (x) (hx : 0 < change7 H a x Q q) : change7 H a x s q < D := by
    refine (e.le _ _ _).lt_of_ne fun h => hx.ne' ((e.toSpan.floor _ _).mp ?_)
    rwa [e.rest_eq hs hc h,← e.rest_eq hs hc hi]
  have hk := aux k (htie.positive hn')
  have hl := aux l (htie.rot.positive hn')
  have hm := aux m (htie.rot.rot.positive hn')
  have hu : floorSet Hᵀ q s = {i,j} :=
    o.peak (hi.symm ▸ e.posD) (hj.trans hi.symm) (hk.trans_eq hi.symm)
      (hl.trans_eq hi.symm) (hm.trans_eq hi.symm)
  have hv : floorSet Hᵀ Q t = {i,j} := by
    have hv (x) : change7 H a x t Q = change7 H a x s q - change7 H a x Q q := by
      rw [change_sub H a x Q q t,change_rev H a x q t,← change_col ht,
        change_rev H a x s q,neg_neg]
    obtain ⟨h₁,h₂⟩ := htie.zero
    have h₃ := e.toSpan.lo k Q
    have h₄ := e.toSpan.lo l Q
    have h₅ := e.toSpan.lo m Q
    have h₆ := e.posD
    apply o.peak <;> simp only [hv] <;> linarith
  have ht' : change7 H a i t q = D ∧ change7 H a j t q = D := by
    rw [change_rev H a i q t,change_rev H a j q t,← change_col ht,← change_col ht,
      change_rev H a i s q,change_rev H a j s q,neg_neg,neg_neg]
    exact ⟨hi,hj⟩
  have sep (u) (h : u ∈ floorSet H i a) (v) (hh : wt Hᵀ v = wt Hᵀ s) : u ≠ v :=
    fun he => (mem_sdiff.mp (e.rest hi h)).2 ((mem_layer _ _).mpr
      ((congrArg (wt Hᵀ) he).trans hh))
  have hh := card_eq_four.mpr ⟨q,Q,s,t,qQ,sep q hq s rfl,sep q hq t ht,
    sep Q hQ s rfl,sep Q hQ t ht,st,(rfl : ({q,Q,s,t} : Finset _) = _)⟩
  have heq (u) (h : change7 H a i u q = change7 H a j u q) :
      gap H i j u = gap H i j q := by
    simp only [change7,gap] at h ⊢
    linarith
  have hd (u) (h : u ∈ ({q,Q,s,t} : Finset _)) : gap H i j u = gap H i j q := by
    simp only [mem_insert,mem_singleton] at h
    have := htie.zero
    rcases h with h|h|h|h
    · rw [h]
    all_goals apply heq; grind only
  obtain ⟨y,hy⟩ := low_mem.mp (mem_inter.mp hs).1
  have hpq : p ≠ q := fun h => e.toSpan.apart (congrArg (wt Hᵀ) h)
  have hpQ : p ≠ Q := fun h => e.posD.ne
    (htie.zero.1.symm.trans ((congrArg (fun u => change7 H a i u q) h.symm).trans (e.high hi).1))
  have hp (u) (h : wt Hᵀ u = wt Hᵀ s) : p ≠ u := by
    rintro rfl
    rw [change_col h] at hy
    simp [change7] at hy
    exact e.posD.ne hy
  have hpn : p ∉ ({q,Q,s,t} : Finset _) := by simp [hpq,hpQ,hp s rfl,hp t ht]
  have hep := heq p ((e.high hi).1.trans (e.high hj).1.symm)
  rcases four_opposite e.mat o.ne hh _ hd (pair_neg e.mat ij hu) (pair_neg e.mat ij hv) with h|h
  · exact (h _ hpn).ne hep.symm
  exact (h _ hpn).ne hep

private lemma Range.disjoint (e : Range H a A p q D) :
    Disjoint (lowCols H a p D) (upCols H a q D) := by
  refine disjoint_left.mpr fun s hl hu => ?_
  have hs := mem_inter.mpr ⟨hl,hu⟩
  rcases e.shorter hs with hc|hc
  · exact e.no_cross_short hs hc
  apply e.inv.no_cross_short (s:=s)
  · rw [low_inv,up_inv]; exact mem_inter.mpr ⟨hu,hl⟩
  rwa [low_inv]



private lemma Box.last (e : Box H a A i j k l m p q) :
    change7 H a m p q < change7 H a i p q := by
  refine (e.ml.trans_eq e.four).lt_of_ne fun he => ?_
  obtain ⟨s,_,_,hs,-⟩ := e.span.mixed
  obtain ⟨x,hx,h₁⟩ := e.span.touches hs
  obtain ⟨y,hy,h₂⟩ := e.span.inv.touches (e.span.mix_inv hs)
  rw [layer_neg] at hy
  rw [change_neg] at h₂
  have aux (t) (ht : t ∉ layer H a) : change7 H a t p q = change7 H a i p q := by
    have := (e.cov _).mp ht
    have := e.eq
    have := e.three
    have := e.four
    grind only
  rw [change_sub H a y s q p,sub_eq_zero] at h₂
  exact disjoint_left.mp e.range.disjoint (low_mem.mpr
    ⟨x,by rw [change_sub H a _ s q p,h₁,sub_zero,aux x hx]⟩)
    (up_mem.mpr ⟨y,h₂.symm.trans (aux y hy)⟩)



private lemma Range.low_sub (e : Range H a A p q D) (hi : change7 H a i p q = D) :
    floorSet H i a ⊆ lowCols H a p D := by
  intro s hs
  exact low_mem.mpr ⟨i,by rw [change_sub H a _ s q p,(e.toSpan.floor _ _).mp hs,hi,sub_zero]⟩

private lemma Box.long (e : Box H a A i j k l m p q) :
    3 ≤ (lowCols H a p (change7 H a i p q)).card := by
  by_contra! hc
  let S := lowCols H a p (change7 H a i p q)
  have aux (x) (hx : change7 H a x p q = change7 H a i p q) : floorSet H x a = S :=
    eq_of_subset_of_card_le (e.range.low_sub hx) (le_trans (by exact Nat.le_of_lt_succ hc)
      (floor_bound e.base.mat x a))
  obtain ⟨Q,qQ,hQ⟩ := second_floor e.base.mat q i a
  have hq : q ∈ floorSet H i a := floor_mem.mpr fun r => e.span.bot r i
  have hlow : S = {q,Q} := by
    symm
    rw [aux i rfl] at hq hQ
    apply eq_of_subset_of_card_le (insert_subset hq (singleton_subset_iff.mpr hQ))
    rw [card_eq_two.mpr ⟨q,Q,qQ,rfl⟩]
    exact Nat.le_of_lt_succ hc
  have ht : Tie H a A i j k l m q Q :=
    ⟨e.toFrame,e.span.bot,qQ,(aux i rfl).trans hlow,(aux j e.eq).trans hlow⟩
  have hk := (aux k e.three).trans hlow
  have hl := (aux l e.four).trans hlow
  have he : wt Hᵀ Q = wt Hᵀ q := by
    by_contra hn
    exact (ht.positive hn).ne' ((e.span.floor _ _).mp (by rw [hk]; simp))
  exact ht.distinct he ((e.base.twin_signs qQ hk).1.trans (e.base.twin_signs qQ hl).1.symm)

private lemma Box.short (e : Box H a A i j k l m p q) :
    (lowCols H a p (change7 H a i p q)).card = 3 ∨
    (lowCols (invertEntries H) a q (change7 (invertEntries H) a i q p)).card = 3 := by
  have hh := card_le_univ (lowCols H a p (change7 H a i p q) ∪ upCols H a q (change7 H a i p q))
  rw [ZMod.card,card_union_of_disjoint e.range.disjoint] at hh
  have h₁ := e.long
  have h₂ := e.inv.long
  rw [change_neg,low_inv] at h₂ ⊢
  omega

private noncomputable def tone (H : Matrix (ZMod 7) (ZMod 7) ℂ) (a A q x s : ZMod 7) :=
  code7 H A x s * (code7 H a A s - code7 H a A q)

private lemma tone_zero (h : CHad H) : tone H a A q x s = 0 ↔ code7 H a A s = code7 H a A q := by
  simp [tone,cnz7 h,sub_eq_zero]

private lemma Base.tone_sum (e : Base H a A) (hx : x ∉ layer H a) (q) :
    ∑ s ∈ floorSet H x a, tone H a A q x s = 0 := by
  have hn := hx
  simp only [e.eq,mem_insert,mem_singleton,not_or] at hn
  have h₁ := low_sum7 e.mat x a hn.1
  have h₂ := low_sum7 e.mat x A hn.2
  have hf : floorSet H x A = floorSet H x a := by simp [floorSet,gap,e.row]
  rw [hf] at h₂
  have hm (s) : tone H a A q x s = code7 H a x s - code7 H A x s * code7 H a A q := by
    unfold Six.tone code7
    field_simp [lnz7 e.mat]
  simp_rw [hm,sum_sub_distrib,← sum_mul,h₁,h₂,zero_mul,sub_zero]

private lemma Base.same_color (e : Base H a A) (hx : x ∉ layer H a)
    (hs : s ∈ floorSet H x a) (q)
    (hh : ∀ t ∈ floorSet H x a, t ≠ s → code7 H a A t = code7 H a A q) :
    code7 H a A s = code7 H a A q := by
  have he := e.tone_sum hx q
  rw [sum_eq_single_of_mem s hs (fun t ht h => (tone_zero e.mat).mpr (hh t ht h))] at he
  exact (tone_zero e.mat).mp he

private structure Short (H : Matrix (ZMod 7) (ZMod 7) ℂ)
    (a A i j k l m p q s t : ZMod 7) (D : ℝ) : Prop extends Frame H a A i j k l m where
  box : Range H a A p q D
  wi : change7 H a i p q = D
  wj : change7 H a j p q = D
  wk : change7 H a k p q = D
  wl : change7 H a l p q = D
  wm : change7 H a m p q < D
  low : lowCols H a p D = {q,s,t}
  qs : q ≠ s
  qt : q ≠ t
  st : s ≠ t

private lemma Box.make (e : Box H a A i j k l m p q)
    (hc : (lowCols H a p (change7 H a i p q)).card = 3) :
    ∃ s t, Short H a A i j k l m p q s t (change7 H a i p q) := by
  have hq : q ∈ lowCols H a p (change7 H a i p q) := low_mem.mpr ⟨i,rfl⟩
  have hd := card_erase_of_mem hq
  rw [hc] at hd
  obtain ⟨s,t,st,ht⟩ := card_eq_two.mp hd
  have hn : q ∉ ({s,t} : Finset _) := by rw [← ht]; exact notMem_erase _ _
  simp only [mem_insert,mem_singleton,not_or] at hn
  exact ⟨s,t,e.toFrame,e.range,rfl,e.eq,e.three,e.four,e.last,by rw [← ht,insert_erase hq],
    hn.1,hn.2,st⟩

private lemma Short.flip (e : Short H a A i j k l m p q s t D) :
    Short H a A i j k l m p q t s D :=
  ⟨e.toFrame,e.box,e.wi,e.wj,e.wk,e.wl,e.wm,e.low.trans (congrArg (insert q) (pair_comm _ _)),
    e.qt,e.qs,e.st.symm⟩



private lemma Short.of_wide (e : Short H a A i j k l m p q s t D)
    (hx : x ∉ layer H a) (hm : x ≠ m) : change7 H a x p q = D := by
  have := (e.cov _).mp hx
  have := e.wi
  have := e.wj
  have := e.wk
  have := e.wl
  grind only

private lemma Short.at_s (e : Short H a A i j k l m p q s t D) :
    s ∈ lowCols H a p D := by rw [e.low]; simp

private lemma Short.second (e : Short H a A i j k l m p q s t D)
    (hx : change7 H a x p q = D) :
    change7 H a x s q = 0 ∨ change7 H a x t q = 0 := by
  obtain ⟨u,hu,he⟩ := second_floor e.base.mat q x a
  have hv := e.box.low_sub hx he
  simp only [e.low,mem_insert,mem_singleton] at hv
  rw [e.box.toSpan.floor] at he
  grind only

private lemma Short.color (e : Short H a A i j k l m p q s t D) :
    code7 H a A s = code7 H a A q := by
  by_contra hn
  have aux (x) (hx : change7 H a x p q = D) : change7 H a x t q = 0 := by
    by_contra hh
    have h₁ := (e.second hx).resolve_right hh
    apply hn
    apply e.base.same_color (e.box.outside hx) ((e.box.toSpan.floor _ _).mpr h₁)
    intro y hy hne
    have hv := e.box.low_sub hx hy
    simp only [e.low,mem_insert,mem_singleton] at hv
    have ht : y ≠ t := fun h => hh ((e.box.toSpan.floor _ _).mp (h ▸ hy))
    have : y = q := by grind only
    rw [this]
  have hi := aux i e.wi
  have hj := aux j e.wj
  have hk := aux k e.wk
  have hl := aux l e.wl
  have hm : change7 H a m t q = 0 := by
    have hv := e.toFrame.rep t q
    unfold Rep at hv
    grind only
  have ht := e.box.toSpan.color (e.toFrame.change_eq hi hj hk hl hm)
  obtain ⟨x,hx⟩ := low_mem.mp e.at_s
  obtain ⟨hD,hz⟩ := e.box.extreme hx
  apply hn
  apply e.base.same_color (e.box.outside hx) ((e.box.toSpan.floor _ _).mpr hz)
  intro y hy hne
  have hv := e.box.low_sub hD hy
  simp only [e.low,mem_insert,mem_singleton] at hv
  grind only

private lemma Short.full (e : Short H a A i j k l m p q s t D)
    (hr : r ∉ lowCols H a p D) (hw : change7 H a x p q = D) : 0 < change7 H a x r q :=
  (e.box.toSpan.lo _ _).lt_of_ne fun he => hr (e.box.low_sub hw
    ((e.box.toSpan.floor _ _).mpr he.symm))

private lemma Short.out (e : Short H a A i j k l m p q s t D)
    (hr : Mixed H a A q r) : r ∉ lowCols H a p D := by
  simp only [e.low,mem_insert,mem_singleton]
  rintro (rfl|rfl|rfl)
  · exact hr rfl
  · exact hr (by rw [e.color])
  exact hr (by rw [e.flip.color])

private lemma Short.m_zero (e : Short H a A i j k l m p q s t D)
    (hr : Mixed H a A q r) : change7 H a m r q = 0 := by
  obtain ⟨x,hx,he⟩ := e.box.toSpan.touches hr
  have hh : x = m := by
    by_contra hn
    exact (e.full (e.out hr) (e.of_wide hx hn)).ne' he
  rwa [← hh]



private lemma Span.only (e : Span H a A p q) (hi : i ∉ layer H a)
    (hs : change7 H a i s q = 0)
    (hh : ∀ x ∉ layer H a, x ≠ i → 0 < change7 H a x s q) :
    code7 H a A s ≠ -code7 H a A q := by
  have ha := change_zero (H:=H) (a:=a) (i:=a) rfl s q
  have hA := change_zero e.toBase.row s q
  have hv : floorSet Hᵀ s q = {a,A,i} := by
    apply floor_peak (a:=a) (i:=i) (by simp)
    · simp only [mem_insert,mem_singleton,change_rev H a _ s q]
      grind only
    intro x hx
    simp only [mem_insert,mem_singleton,not_or] at hx
    have hn : x ∉ layer H a := by simp [e.toBase.eq,hx.1,hx.2.1]
    simp only [change_rev H a _ s q,hs,neg_zero,neg_lt_zero]
    exact hh x hn hx.2.2
  have hne : s ≠ q := by
    rintro rfl
    obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (show 1 < (layer H a)ᶜ.card by rw [e.toBase.card]; decide)
    by_cases he : x = i
    · simpa [change7] using hh y (mem_compl.mp hy) (by grind only)
    simpa [change7] using hh x (mem_compl.mp hx) he
  have hu := rel_sum e.mat hne a
  simp only [e.toBase.eq,mem_insert,mem_singleton,not_or] at hi
  rw [hv,sum_insert (by simp [e.pair,Ne.symm hi.1]),sum_pair (Ne.symm hi.2),rel_self e.mat] at hu
  intro hn
  have hx : rel H a q s A = -1 := by
    rw [rel,cross_codes e.mat,hn,neg_div,div_self (cnz7 e.mat _ _ _)]
  apply div_ne_zero (cnz7 e.mat.transpose q s i) (cnz7 e.mat.transpose q s a)
  change rel H a q s i = 0
  linear_combination hu - hx

private lemma Short.m_top (e : Short H a A i j k l m p q s t D)
    (hr : r ∈ floorSet H a m) :
    r ∉ lowCols H a p D ∧ code7 H a A r = code7 H a A p := by
  have hi := e.toFrame.rotate.out
  have hz : change7 (invertEntries H) a m r p = 0 :=
    (e.box.toSpan.inv.floor _ _).mp (by rw [floor_neg]; exact hr)
  have hp := e.box.toSpan.lone (s:=p) fun _ hx => e.box.toSpan.pos hx
  have hout : r ∉ lowCols H a p D := by
    intro hv
    have hs : code7 H a A r = code7 H a A q := by
      simp only [e.low,mem_insert,mem_singleton] at hv
      rcases hv with rfl|rfl|rfl
      · rfl
      · exact e.color
      exact e.flip.color
    apply e.box.toSpan.inv.only (by rw [layer_neg]; exact hi) hz
    · intro x hx hm
      rw [layer_neg] at hx
      apply (e.box.toSpan.inv.lo _ _).lt_of_ne
      intro he
      rw [change_neg,change_sub H a x r q p,eq_comm,sub_eq_zero] at he
      exact disjoint_left.mp e.box.disjoint hv (up_mem.mpr ⟨x,he.symm.trans (e.of_wide hx hm)⟩)
    simp only [code7_neg,hs,hp,inv_neg,neg_neg]
  refine ⟨hout,?_⟩
  rw [hp]
  apply e.box.toSpan.lone
  intro x hx
  by_cases hm : x = m
  · rw [change_neg,change_sub H a m r q p,sub_eq_zero] at hz
    rw [hm,← hz]
    exact e.box.toSpan.pos hi
  exact e.full hout (e.of_wide hx hm)

private lemma Short.cover (e : Short H a A i j k l m p q s t D)
    (hr : Mixed H a A q r) (hu : Mixed H a A q u) (hru : r ≠ u) :
    ∀ v ∉ lowCols H a p D, v ≠ r → v ≠ u → v ∈ floorSet H a m := by
  have aux (x) (hx : Mixed H a A q x) : x ∉ floorSet H a m := by
    intro h
    apply hx
    rw [(e.m_top h).2,e.box.toSpan.lone (s:=p) (fun _ hx => e.box.toSpan.pos hx),neg_sq]
  have h₁ := aux _ hr
  have h₂ := aux _ hu
  have h₃ : insert r (insert u (floorSet H a m)) ⊆ (lowCols H a p D)ᶜ :=
    insert_subset (mem_compl.mpr (e.out hr)) (insert_subset (mem_compl.mpr (e.out hu))
      fun _ h => mem_compl.mpr (e.m_top h).1)
  have he : (lowCols H a p D)ᶜ = insert r (insert u (floorSet H a m)) := by
    symm
    apply eq_of_subset_of_card_le h₃
    rw [card_compl,e.low,card_eq_three.mpr ⟨q,s,t,e.qs,e.qt,e.st,rfl⟩,ZMod.card,
      card_insert_of_notMem (by simp [hru,h₁]),card_insert_of_notMem h₂]
    have := floor_bound e.base.mat a m
    omega
  intro v hv hv₁ hv₂
  have h := mem_compl.mpr hv
  simpa [he,hv₁,hv₂] using h

private lemma Short.link (e : Short H a A i j k l m p q s t D)
    (hr : Mixed H a A q r) (hu : Mixed H a A q u) (hru : r ≠ u)
    (h : change7 H a x r q = D) : change7 H a x u q = D := by
  have hw := (e.box.high h).1
  have hr' : r ∈ floorSet (invertEntries H) x a := by
    rw [e.box.toSpan.inv.floor,change_neg]
    exact (e.box.high h).2
  by_contra hn
  have ht := e.box.toSpan.inv.toBase.same_color (by rw [layer_neg]; exact e.box.outside h)
    hr' p (by
      intro v hv hv'
      have he := (e.box.toSpan.inv.floor _ _).mp hv
      rw [change_neg,change_sub H a x v q p,sub_eq_zero,hw] at he
      have hnv : v ≠ u := fun h => hn (h ▸ he.symm)
      have hv₁ := e.cover hr hu hru v (fun hm => disjoint_left.mp e.box.disjoint hm
        (up_mem.mpr ⟨x,he.symm⟩)) hv' hnv
      simp only [code7_neg,(e.m_top hv₁).2])
  exact e.box.toSpan.mix_inv hr (by rw [ht])



private def TwoOf (d x y z w : ℝ) : Prop :=
  (x = d ∧ (y = d ∨ z = d ∨ w = d)) ∨ (y = d ∧ (z = d ∨ w = d)) ∨ (z = d ∧ w = d)

private def Matched (x y z w : ℝ) : Prop :=
  (x = y ∧ z = w) ∨ (x = z ∧ y = w) ∨ (x = w ∧ y = z)

private lemma matched {x y z w b u v c d : ℝ}
    (h : TwoOf 0 x y z w) (hn : 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ w ∧ 0 ≤ b)
    (hp : 0 < u ∧ 0 < v ∧ 0 < c ∧ 0 < d)
    (hr : Rep x y z w b) (hs : Rep (x-u) (y-v) (z-c) (w-d) b) :
    Matched x y z w := by
  unfold TwoOf at h
  obtain ⟨r₁,r₂,r₃,r₄,-⟩ := hr
  have hv := hs.2.2.2.2.1
  unfold Matched
  rcases h with ⟨h₁,h₂|h₂|h₂⟩ | ⟨h₁,h₂|h₂⟩ | ⟨h₁,h₂⟩
  all_goals subst_vars; grind only

private def Good (d u v x y x' y' : ℝ) : Prop :=
  u = d ∧ v = d ∧ x = y ∧ x' = y'

private def Choice4 (d u v c b x y z w x' y' z' w' : ℝ) : Prop :=
  Good d u v x y x' y' ∨ Good d u c x z x' z' ∨ Good d u b x w x' w' ∨
    Good d v c y z y' z' ∨ Good d v b y w y' w' ∨ Good d c b z w z' w'

private lemma choose_matching {d u v c b x y z w x' y' z' w' s : ℝ}
    (hd : 0 < d) (hD : u ≤ d ∧ v ≤ d ∧ c ≤ d ∧ b ≤ d)
    (h : TwoOf d u v c b)
    (h₁ : Matched x y z w) (h₂ : Matched x' y' z' w') (he : x = 0 ∨ y = 0 ∨ z = 0 ∨ w = 0)
    (ha : (x = 0 ∨ x' = 0) ∧ (y = 0 ∨ y' = 0) ∧ (z = 0 ∨ z' = 0) ∧ (w = 0 ∨ w' = 0))
    (hn : 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ w ∧ 0 ≤ s)
    (hr : Rep (u-x) (v-y) (c-z) (b-w) (-s))
    (nz : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ w ≠ 0) :
    Choice4 d u v c b x y z w x' y' z' w' := by
  unfold Matched at h₁ h₂
  unfold TwoOf at h
  obtain ⟨r₁,r₂,r₃,r₄,-⟩ := hr
  unfold Choice4 Good
  rcases h₁ with ⟨h₁,h₃⟩|⟨h₁,h₃⟩|⟨h₁,h₃⟩
  all_goals by_cases hx : x = 0 <;> subst_vars <;> grind only

private lemma Short.pairs (e : Short H a A i j k l m p q s t D) {v : ZMod 7}
    (h : ∃ u, change7 H a u v r = D) :
    TwoOf D (change7 H a i v r) (change7 H a j v r)
      (change7 H a k v r) (change7 H a l v r) := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy,he⟩ := e.box.two hx
  have h₁ := (e.cov _).mp (e.box.outside hx)
  have h₂ := (e.cov _).mp (e.box.outside he)
  have h₃ := e.wm
  have hu : change7 H a m v r ≤ change7 H a m p q :=
    sub_le_sub (e.box.top v m) (e.box.bot r m)
  unfold TwoOf
  grind only

private lemma Short.two_zero (e : Short H a A i j k l m p q s t D) :
    TwoOf 0 (change7 H a i s q) (change7 H a j s q)
      (change7 H a k s q) (change7 H a l s q) := by
  have hh := e.pairs (low_mem.mp e.at_s)
  simp only [change_sub H a _ s q p,e.wi,e.wj,e.wk,e.wl,TwoOf] at hh
  unfold TwoOf
  grind only

private lemma Short.high (e : Short H a A i j k l m p q s t D)
    (hr : Mixed H a A q r) :
    TwoOf D (change7 H a i r q) (change7 H a j r q)
      (change7 H a k r q) (change7 H a l r q) := by
  obtain ⟨x,hx,he⟩ := e.box.toSpan.inv.touches (e.box.toSpan.mix_inv hr)
  rw [layer_neg] at hx
  rw [change_neg,change_sub H a x r q p,sub_eq_zero] at he
  have hn : x ≠ m := by
    intro h
    subst x
    exact (e.box.toSpan.pos hx).ne' (he.trans (e.m_zero hr))
  exact e.pairs ⟨x,he.symm.trans (e.of_wide hx hn)⟩

private lemma Short.matched (e : Short H a A i j k l m p q s t D) (hr : Mixed H a A q r) :
    Matched (change7 H a i s q) (change7 H a j s q)
      (change7 H a k s q) (change7 H a l s q) := by
  have hh := e.toFrame.rep s r
  simp only [change_sub H a _ r q s,e.m_zero hr,sub_zero] at hh
  have hu {x} := e.full (x:=x) (e.out hr)
  have hl := e.box.toSpan.lo
  exact Six.matched e.two_zero ⟨hl _ _,hl _ _,hl _ _,hl _ _,hl _ _⟩
    ⟨hu e.wi,hu e.wj,hu e.wk,hu e.wl⟩ (e.toFrame.rep _ _) hh



private lemma Short.six (e : Short H a A i j k l m p q s t D)
    (hr : Mixed H a A q r) (hu : Mixed H a A q u) (hru : r ≠ u)
    {x y : ZMod 7} (hne : x ≠ y)
    (h : Good D (change7 H a x r q) (change7 H a y r q) (change7 H a x s q)
      (change7 H a y s q) (change7 H a x t q) (change7 H a y t q)) : False := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  have hxy : wt H x ≠ wt H y := fun he => hne (e.base.single x (e.box.outside h₁) y he)
  have hp : p ∉ lowCols H a p D := by
    rw [low_mem]
    simp [change7,e.box.posD.ne]
  have hn (z) (hz : Mixed H a A q z) : p ≠ z := by
    rintro rfl
    exact hz (by rw [e.box.toSpan.lone (s:=p) (fun _ hx => e.box.toSpan.pos hx),neg_sq])
  let S := insert p (insert r (insert u (lowCols H a p D)))
  have hc : S.card = 6 := by
    unfold S
    rw [card_insert_of_notMem (by simp [hn _ hr,hn _ hu,hp]),
      card_insert_of_notMem (by simp [hru,e.out hr]),card_insert_of_notMem (e.out hu),
      e.low,card_eq_three.mpr ⟨q,s,t,e.qs,e.qt,e.st,rfl⟩]
  have h₅ := (e.box.high h₁).1
  have h₆ := (e.box.high h₂).1
  have h₇ := e.link hr hu hru h₁
  have h₈ := e.link hr hu hru h₂
  have hh (v) (hv : v ∈ S) : gap H x y v = gap H x y q := by
    have hz : change7 H a x v q = change7 H a y v q := by
      simp only [S,e.low,mem_insert,mem_singleton] at hv
      have hq₁ : change7 H a x q q = 0 := by simp [change7]
      have hq₂ : change7 H a y q q = 0 := by simp [change7]
      grind only
    simp only [change7,gap] at hz ⊢
    linarith
  have := equal_few e.base.mat hxy _ hh
  omega

private lemma Short.nonzero (e : Short H a A i j k l m p q s t D)
    (hr : Mixed H a A q r) (hu : Mixed H a A q u) (hru : r ≠ u)
    (hz : change7 H a i s q ≠ 0 ∨ change7 H a j s q ≠ 0 ∨
      change7 H a k s q ≠ 0 ∨ change7 H a l s q ≠ 0) : False := by
  have hh := e.toFrame.rep r s
  simp only [change_sub H a _ s q r,e.m_zero hr,zero_sub] at hh
  have hl := e.box.toSpan.lo
  have hd := e.box.le
  have he : change7 H a i s q = 0 ∨ change7 H a j s q = 0 ∨
      change7 H a k s q = 0 ∨ change7 H a l s q = 0 := by
    have ht := e.two_zero
    unfold TwoOf at ht
    tauto
  have h := choose_matching e.box.posD ⟨hd _ _ _,hd _ _ _,hd _ _ _,hd _ _ _⟩
    (e.high hr) (e.matched hr) (e.flip.matched hr) he
    ⟨e.second e.wi,e.second e.wj,e.second e.wk,e.second e.wl⟩
    ⟨hl _ _,hl _ _,hl _ _,hl _ _,hl _ _⟩ hh hz
  rcases h with h|h|h|h|h|h
  · exact e.six hr hu hru e.ij h
  · exact e.six hr hu hru e.ik h
  · exact e.six hr hu hru e.il h
  · exact e.six hr hu hru e.jk h
  · exact e.six hr hu hru e.jl h
  exact e.six hr hu hru e.kl h

private lemma Short.all_zero (e : Short H a A i j k l m p q s t D) : wt Hᵀ s = wt Hᵀ q := by
  obtain ⟨r,u,hru,hr,hu⟩ := e.box.toSpan.mixed
  have hz := e.nonzero hr hu hru
  have hv := e.toFrame.rep s q
  unfold Rep at hv
  apply e.toFrame.change_eq <;> grind only

private lemma Short.impossible (e : Short H a A i j k l m p q s t D) : False := by
  have hsub : ({q,s,t} : Finset _) ⊆ layer Hᵀ q := by
    simp [insert_subset_iff,mem_layer,e.all_zero,e.flip.all_zero]
  have hh := (card_le_card hsub).trans (e.base.small q)
  rw [card_eq_three.mpr ⟨q,s,t,e.qs,e.qt,e.st,rfl⟩] at hh
  contradiction

private lemma Box.impossible (e : Box H a A i j k l m p q) : False := by
  rcases e.short with h|h
  · obtain ⟨s,t,f⟩ := e.make h
    exact f.impossible
  obtain ⟨s,t,f⟩ := e.inv.make h
  exact f.impossible

private lemma no_six (h : CHad H) (hr₂ : ∀ i, (layer H i).card ≤ 2)
    (hc₂ : ∀ i, (layer Hᵀ i).card ≤ 2) (hr : countLayers H = 6) (hc : 6 ≤ countLayers Hᵀ) :
    False := by
  obtain ⟨a,A,ha,he,hu⟩ := pair_six h hr₂ hr
  have b : Base H a A := ⟨h,ha,he,hu,hc₂⟩
  obtain ⟨i,j,k,l,m,p,q,e⟩ := b.box hc
  exact e.impossible


end Six

namespace Seven


/- The partial order at the anchor column q. An edge (i,j) means that, after normalizing column q
to zero, row i is entrywise at least row j. -/
private structure Full (H : Matrix (ZMod 7) (ZMod 7) ℂ) : Prop where
  mat : CHad H
  rows : Function.Injective (wt H)
  cols : Function.Injective (wt Hᵀ)

variable {s t l w : ZMod 7}

private lemma full_of_count (h : CHad H) (hr : 6 < countLayers H)
    (hc : 6 < countLayers Hᵀ) : Full H := by
  classical
  have aux (H : Matrix (ZMod 7) (ZMod 7) ℂ) (h : 6 < countLayers H) :
      Function.Injective (wt H) := by
    apply Set.injOn_univ.mp
    rw [← coe_univ,← card_image_iff]
    have := card_image_le (s:=univ) (f:=wt H)
    change 6 < (univ.image (wt H)).card at h
    rw [card_univ,ZMod.card] at this ⊢
    omega
  exact ⟨h,aux H hr,aux Hᵀ hc⟩

private lemma Full.inv (e : Full H) : Full (invertEntries H) := by
  refine ⟨chad_invert e.mat,fun i j h => e.rows ?_,fun i j h => e.cols ?_⟩
  all_goals simp only [funext_iff,wt_transpose,wt_neg,neg_inj] at h ⊢; exact h

private lemma Full.transpose (e : Full H) : Full Hᵀ := ⟨e.mat.transpose,e.cols,e.rows⟩

private def Edge (H : Matrix (ZMod 7) (ZMod 7) ℂ) (q i j : ZMod 7) : Prop :=
  i ≠ j ∧ q ∈ floorSet H i j

private noncomputable def edges (H : Matrix (ZMod 7) (ZMod 7) ℂ) (q : ZMod 7) :=
  (univ : Finset (ZMod 7)).offDiag.filter fun ij => q ∈ floorSet H ij.1 ij.2

private noncomputable def thin (H : Matrix (ZMod 7) (ZMod 7) ℂ) (q : ZMod 7) :=
  (edges H q).filter fun ij => (floorSet H ij.1 ij.2).card = 2

private def fee (n : ℕ) := if n = 2 then 6 else if n = 3 then 4 else 3

private noncomputable def score (H : Matrix (ZMod 7) (ZMod 7) ℂ) (q : ZMod 7) :=
  ∑ ij ∈ edges H q, fee (floorSet H ij.1 ij.2).card

private lemma edge_mem : (i,j) ∈ edges H q ↔ Edge H q i j := by
  simp [edges,mem_offDiag,Edge]

private lemma thin_mem : (i,j) ∈ thin H q ↔ Edge H q i j ∧ (floorSet H i j).card = 2 := by
  simp only [thin,mem_filter,edge_mem]

private lemma Full.asym (e : Full H) (h : Edge H q i j) : ¬Edge H q j i := by
  intro h'
  have aux (s) : gap H i j s = gap H i j q := by
    have h₁ := (floor_mem.mp h.2) s
    have h₂ := (floor_mem.mp h'.2) s
    unfold gap at *
    linarith
  have hz := aux 0
  rw [gap,wt_zero e.mat,wt_zero e.mat,sub_self] at hz
  exact h.1 (e.rows (funext fun s => sub_eq_zero.mp ((aux s).trans hz.symm)))

private lemma Full.chain (e : Full H) (h : Edge H q i j) (h' : Edge H q j k) :
    Edge H q i k ∧ floorSet H i k = floorSet H i j ∩ floorSet H j k := by
  have hh (s) : gap H i k s = gap H i j s + gap H j k s := by unfold gap; ring
  have ha := floor_mem.mp h.2
  have hb := floor_mem.mp h'.2
  have hc := floor_mem.mpr (show ∀ s, gap H i k q ≤ gap H i k s from
    fun s => by rw [hh,hh]; exact add_le_add (ha _) (hb _))
  refine ⟨⟨fun he => e.asym h (he ▸ h'),hc⟩,?_⟩
  ext s
  simp only [mem_inter,floor_mem]
  constructor
  · intro ht
    have hu := ht q
    rw [hh,hh] at hu
    constructor <;> intro t <;> linarith [ha s,hb s,ha t,hb t]
  rintro ⟨h₁,h₂⟩ t
  rw [hh,hh]
  exact add_le_add (h₁ _) (h₂ _)

private lemma two_support (h : Edge H q i j) (hc : (floorSet H i j).card = 2) :
    ∃ s, q ≠ s ∧ floorSet H i j = {q,s} := by
  obtain ⟨s,t,hst,he⟩ := card_eq_two.mp hc
  have hh := h.2
  simp only [he,mem_insert,mem_singleton] at hh
  rcases hh with rfl|rfl
  · exact ⟨t,hst,he⟩
  exact ⟨s,hst.symm,he.trans (pair_comm _ _)⟩

private lemma Full.bipartite (e : Full H) (h : (i,j) ∈ thin H q) (h' : (j,k) ∈ thin H q) :
    False := by
  obtain ⟨he,hs⟩ := thin_mem.mp h
  obtain ⟨he',hs'⟩ := thin_mem.mp h'
  obtain ⟨-,hu⟩ := e.chain he he'
  have hi : floorSet H i j = floorSet H i k := (eq_of_subset_of_card_le
    (by rw [hu]; exact inter_subset_left) (hs.le.trans (floor_bound e.mat i k))).symm
  have hj : floorSet H j k = floorSet H i k := (eq_of_subset_of_card_le
    (by rw [hu]; exact inter_subset_right) (hs'.le.trans (floor_bound e.mat i k))).symm
  obtain ⟨s,hq,hf⟩ := two_support he hs
  have h₁ := Six.pair_neg e.mat.transpose hq hf
  have h₂ := Six.pair_neg e.mat.transpose hq (hj.trans (hi.symm.trans hf))
  have h₃ := Six.pair_neg e.mat.transpose hq (hi.symm.trans hf)
  apply mul_ne_zero ne_two_k7 (cnz7 e.mat.transpose q s j)
  linear_combination h₁ + h₂ - h₃

private lemma fee_est (n : ℕ) (hn : 2 ≤ n) : 12 ≤ n * fee n := by
  unfold fee; split_ifs <;> omega

private lemma Full.total (e : Full H) : 504 ≤ ∑ q, score H q := by
  simp only [score,edges,sum_filter]
  rw [sum_comm]
  let S := (univ : Finset (ZMod 7)).offDiag
  have h : S.card = 42 := by simp [S,offDiag_card,ZMod.card]
  calc
    504 = ∑ _ij ∈ S, 12 := by rw [sum_const,h]; rfl
    _ ≤ _ := by
      refine sum_le_sum fun ij _ => ?_
      rw [sum_ite_mem,univ_inter,sum_const,smul_eq_mul]
      exact fee_est _ (floor_bound e.mat _ _)



private noncomputable def costly (H : Matrix (ZMod 7) (ZMod 7) ℂ) (q : ZMod 7) :=
  (edges H q).filter fun ij => 4 ≤ (floorSet H ij.1 ij.2).card

private lemma score_bound (e : Full H) (q) :
    score H q + (costly H q).card = 4 * (edges H q).card + 2 * (thin H q).card := by
  have hh (ij : ZMod 7 × ZMod 7) :
      fee (floorSet H ij.1 ij.2).card + (if 4 ≤ (floorSet H ij.1 ij.2).card then 1 else 0) =
        4 + (if (floorSet H ij.1 ij.2).card = 2 then 2 else 0) := by
    have := floor_bound e.mat ij.1 ij.2
    unfold fee; split_ifs <;> omega
  have hu := sum_congr (s₁:=edges H q) rfl fun ij _ => hh ij
  simp only [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_one] at hu
  simp only [score,costly,thin]
  omega

private lemma thin_sub (H : Matrix (ZMod 7) (ZMod 7) ℂ) (q) : thin H q ⊆ edges H q :=
  filter_subset _ _

private structure Dense (H : Matrix (ZMod 7) (ZMod 7) ℂ) (q : ZMod 7) : Prop extends Full H where
  many : 13 ≤ (edges H q).card
  high : 72 ≤ score H q

private lemma Dense.bound (e : Dense H q) :
    72 + (costly H q).card ≤ 4 * (edges H q).card + 2 * (thin H q).card :=
  (Nat.add_le_add_right e.high _).trans_eq (score_bound e.toFull q)

private lemma assert_swap (q : ZMod 7) (H : Matrix (ZMod 7) (ZMod 7) ℂ) :
    edges (invertEntries H) q = (edges H q).image Prod.swap := by
  ext ⟨i,j⟩
  simp [edges,mem_offDiag,mem_image,Prod.swap,floor_neg,Prod.exists,eq_comm]

private lemma Dense.inv (e : Dense H q) : Dense (invertEntries H) q := by
  refine ⟨e.toFull.inv,?_,?_⟩
  · rw [assert_swap,card_image_of_injective _ Prod.swap_injective]
    exact e.many
  rw [score,assert_swap,sum_image Prod.swap_injective.injOn]
  simp only [Prod.fst_swap,Prod.snd_swap,floor_neg]
  exact e.high

private structure Flat (H : Matrix (ZMod 7) (ZMod 7) ℂ) : Prop extends Full H where
  twelve : ∀ q, (edges H q).card = 12
  all : ∀ q, thin H q = edges H q

private lemma Full.flat (e : Full H) (hn : ¬∃ q, Dense H q) : Flat H := by
  have aux (q) (h : 72 ≤ score H q) :
      score H q = 72 ∧ (edges H q).card = 12 ∧ thin H q = edges H q := by
    have hm : ¬13 ≤ (edges H q).card := fun hu => hn ⟨q,e,hu,h⟩
    have hh := score_bound e q
    have := card_le_card (thin_sub H q)
    exact ⟨by omega,by omega,eq_of_subset_of_card_le (thin_sub H q) (by omega)⟩
  have hn (q) : 72 ≤ score H q := by
    by_contra! hx
    have hl (s) : score H s ≤ 72 :=
      le_of_not_gt fun he => he.ne (aux s he.le).1.symm
    have hh := sum_lt_sum (s:=univ) (f:=score H) (g:=fun _ => 72)
      (fun s _ => hl s) ⟨q,mem_univ _,hx⟩
    simp only [sum_const,card_univ,ZMod.card,smul_eq_mul] at hh
    exact hh.not_ge e.total
  exact ⟨e,fun q => (aux q (hn q)).2.1,fun q => (aux q (hn q)).2.2⟩

private lemma Flat.two (e : Flat H) (h : Edge H q i j) : (floorSet H i j).card = 2 :=
  (thin_mem.mp (by rw [e.all]; exact edge_mem.mpr h)).2

private lemma Flat.inv (e : Flat H) : Flat (invertEntries H) := by
  refine ⟨e.toFull.inv,fun q => ?_,fun q => ?_⟩
  · rw [assert_swap,card_image_of_injective _ Prod.swap_injective,e.twelve]
  ext ⟨i,j⟩
  rw [thin_mem,edge_mem]
  simp only [Edge,floor_neg]
  exact and_iff_left_of_imp fun h => e.two (q:=q) ⟨h.1.symm,h.2⟩

private noncomputable def src (H : Matrix (ZMod 7) (ZMod 7) ℂ) (q : ZMod 7) :=
  (thin H q).image Prod.fst

private lemma src_mem : i ∈ src H q ↔ ∃ j, (i,j) ∈ thin H q := by
  simp [src,Prod.exists]

private lemma Full.target (e : Full H) (h : (i,j) ∈ thin H q) : j ∉ src H q := by
  intro hh
  obtain ⟨k,hk⟩ := src_mem.mp hh
  exact e.bipartite h hk

private lemma Flat.biclique (e : Flat H) (q) :
    edges H q = src H q ×ˢ (src H q)ᶜ ∧
      ((src H q).card = 3 ∨ (src H q).card = 4) := by
  have hsub : edges H q ⊆ src H q ×ˢ (src H q)ᶜ := by
    rintro ⟨i,j⟩ h
    rw [← e.all] at h
    exact mem_product.mpr ⟨src_mem.mpr ⟨j,h⟩,mem_compl.mpr (e.toFull.target h)⟩
  have h := card_le_card hsub
  rw [e.twelve,card_product,card_compl,ZMod.card] at h
  have hc := card_le_univ (src H q)
  rw [ZMod.card] at hc
  have he : (src H q).card = 3 ∨ (src H q).card = 4 := by
    generalize (src H q).card = n at *
    interval_cases n <;> first | contradiction | decide
  refine ⟨eq_of_subset_of_card_le hsub ?_,he⟩
  rw [e.twelve,card_product,card_compl,ZMod.card]
  rcases he with hh|hh <;> rw [hh]

private noncomputable def line (H : Matrix (ZMod 7) (ZMod 7) ℂ) (i : ZMod 7) :=
  univ.filter fun q => i ∈ src H q

private lemma line_mem : q ∈ line H i ↔ i ∈ src H q := by simp [line]

private lemma Flat.cut (e : Flat H) : Edge H q i j ↔ i ∈ src H q ∧ j ∉ src H q := by
  rw [← edge_mem,(e.biclique _).1,mem_product,mem_compl]

private lemma Flat.diff (e : Flat H) (h : i ≠ j) : line H i \ line H j = floorSet H i j := by
  ext q
  rw [mem_sdiff,line_mem,line_mem,← e.cut,Edge,and_iff_right h]

private lemma Flat.two_diff (e : Flat H) (h : i ≠ j) : (line H i \ line H j).card = 2 := by
  obtain ⟨q,hq⟩ := card_pos.mp ((by decide : 0 < 2).trans_le (floor_bound e.mat i j))
  rw [e.diff h]
  exact e.two (q:=q) ⟨h,hq⟩



private lemma Flat.regular (e : Flat H) (i j) : (line H i).card = (line H j).card := by
  by_cases he : i = j
  · rw [he]
  have hu := card_sdiff_add_card_inter (line H i) (line H j)
  have hv := card_sdiff_add_card_inter (line H j) (line H i)
  rw [e.two_diff he] at hu
  rw [e.two_diff (Ne.symm he),inter_comm] at hv
  exact hu.symm.trans hv

private lemma incidence (H : Matrix (ZMod 7) (ZMod 7) ℂ) (S : Finset (ZMod 7)) :
    ∑ q, (S ∩ src H q).card = ∑ i ∈ S, (line H i).card := by
  simp only [line,card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_ite_mem, sum_const,smul_eq_mul,mul_one]

private lemma Flat.src_inv (e : Flat H) (q) : src (invertEntries H) q = (src H q)ᶜ := by
  ext i
  rw [src_mem,mem_compl,e.inv.all]
  simp only [edge_mem,Edge,floor_neg]
  constructor
  · rintro ⟨j,hj,h⟩
    exact (e.cut.mp (show Edge H q j i from ⟨hj.symm,h⟩)).2
  intro h
  have hc := (e.biclique q).2
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (src H q).card by omega)
  have he := e.cut.mpr ⟨hj,h⟩
  exact ⟨j,he.1.symm,he.2⟩

private structure Design (H : Matrix (ZMod 7) (ZMod 7) ℂ) : Prop extends Flat H where
  row : ∀ i, (line H i).card = 3
  col : ∀ q, (src H q).card = 3

private lemma Flat.design (e : Flat H) (h : (src H q).card = 3) : Design H := by
  have hh := incidence H univ
  simp only [univ_inter] at hh
  have aux : ∑ q, (src H q).card = 7 * (line H 0).card := by
    rw [hh,sum_eq_card_nsmul (b:=(line H 0).card) (fun i _ => e.regular i 0),
      card_univ,ZMod.card,smul_eq_mul]
  have h₁ := sum_le_sum (s:=univ) (f:=fun _ => 3) (g:=fun q => (src H q).card)
    (fun i _ => by have := (e.biclique i).2; omega)
  have h₂ := sum_lt_sum (s:=univ) (g:=fun _ => 4) (f:=fun q => (src H q).card)
    (fun i _ => by have := (e.biclique i).2; omega) ⟨q,mem_univ _,by omega⟩
  simp only [aux,sum_const,card_univ,ZMod.card,smul_eq_mul] at h₁ h₂
  have h₃ : (line H 0).card = 3 := by omega
  refine ⟨e,fun i => (e.regular i 0).trans h₃,fun p => ?_⟩
  by_contra hn
  have hu := sum_lt_sum (s:=univ) (f:=fun _ => 3) (g:=fun q => (src H q).card)
    (fun i _ => by have := (e.biclique i).2; omega)
    ⟨p,mem_univ _,by have := (e.biclique p).2; omega⟩
  simp only [aux,sum_const,card_univ,ZMod.card,smul_eq_mul,h₃] at hu
  omega

private lemma Design.inter (e : Design H) (h : i ≠ j) : (line H i ∩ line H j).card = 1 := by
  have hh := card_sdiff_add_card_inter (line H i) (line H j)
  rw [e.row,e.toFlat.two_diff h] at hh
  omega

private lemma Design.join (e : Design H) (h : p ≠ q) : (src H p ∩ src H q).card = 1 := by
  have aux (r) (hr : r ≠ p) : (src H p ∩ src H r).card ≤ 1 := by
    by_contra! hn
    obtain ⟨i,hi,j,hj,ij⟩ := one_lt_card.mp hn
    have hh : 1 < (line H i ∩ line H j).card :=
      one_lt_card.mpr ⟨p,mem_inter.mpr ⟨line_mem.mpr (mem_inter.mp hi).1,
        line_mem.mpr (mem_inter.mp hj).1⟩,r,mem_inter.mpr ⟨line_mem.mpr (mem_inter.mp hi).2,
        line_mem.mpr (mem_inter.mp hj).2⟩,hr.symm⟩
    rw [e.inter ij] at hh
    contradiction
  have hh := incidence H (src H p)
  simp only [e.row,sum_const,e.col,smul_eq_mul] at hh
  rw [← sum_erase_add _ _ (mem_univ p),inter_self,e.col] at hh
  apply (aux q h.symm).eq_or_lt.resolve_right
  intro he
  have ht := sum_lt_sum (s:=univ.erase p) (f:=fun r => (src H p ∩ src H r).card)
    (g:=fun _ => 1) (fun r hr => aux r (mem_erase.mp hr).1)
    ⟨q,mem_erase.mpr ⟨h.symm,mem_univ _⟩,he⟩
  rw [sum_const,card_erase_of_mem (mem_univ p),card_univ,ZMod.card,smul_eq_mul] at ht
  omega

private lemma Design.miss (e : Design H) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hi : i ∈ src H p) (hj : i ∈ src H q) (hn : i ∉ src H r) :
    ∃ j, j ∉ src H p ∧ j ∉ src H q ∧ j ∉ src H r := by
  have h₁ := card_union_add_card_inter (src H p) (src H q)
  rw [e.col,e.col,e.join hpq] at h₁
  have h₂ := card_union_add_card_inter (src H p ∪ src H q) (src H r)
  rw [e.col] at h₂
  have h₃ := card_union_add_card_inter (src H p ∩ src H r) (src H q ∩ src H r)
  rw [e.join hpr,e.join hqr,← union_inter_distrib_right] at h₃
  have h₄ : Disjoint (src H p ∩ src H r) (src H q ∩ src H r) := by
    refine disjoint_left.mpr fun j hj' hk => hn ?_
    have he := card_le_one.mp (e.join hpq).le i (mem_inter.mpr ⟨hi,hj⟩) j
      (mem_inter.mpr ⟨(mem_inter.mp hj').1,(mem_inter.mp hk).1⟩)
    rw [he]
    exact (mem_inter.mp hj').2
  rw [disjoint_iff_inter_eq_empty.mp h₄,card_empty] at h₃
  obtain ⟨j,h⟩ := card_pos.mp (show 0 < (src H p ∪ src H q ∪ src H r)ᶜ.card by
    rw [card_compl,ZMod.card]; omega)
  simp only [mem_compl,mem_union,not_or] at h
  exact ⟨j,h.1.1,h.1.2,h.2⟩



private lemma Design.sign (e : Design H) (hpq : p ≠ q) (hp : i ∈ src H p) (hq : i ∈ src H q)
    (hp' : j ∉ src H p) (hq' : j ∉ src H q) :
    code7 Hᵀ p q i = -code7 Hᵀ p q j := by
  have he := e.toFlat.cut.mpr ⟨hp,hp'⟩
  apply Six.pair_neg e.mat.transpose hpq
  symm
  exact eq_of_subset_of_card_le (insert_subset he.2 (singleton_subset_iff.mpr
    (e.toFlat.cut.mpr ⟨hq,hq'⟩).2)) (by rw [transpose_transpose,e.toFlat.two he,card_eq_two.mpr ⟨p,q,hpq,rfl⟩])

private lemma Design.triangle (e : Design H) (hpq : p ≠ q) (hp : i ∈ src H p) (hq : i ∈ src H q)
    (hr : i ∉ src H r) (ha : a ∈ src H p ∩ src H r) (hb : b ∈ src H q ∩ src H r) :
    code7 Hᵀ r p a / code7 Hᵀ r p i = -(code7 Hᵀ r q b / code7 Hᵀ r q i) := by
  have hpr : p ≠ r := fun h => hr (h ▸ hp)
  have hqr : q ≠ r := fun h => hr (h ▸ hq)
  obtain ⟨t,h₁,h₂,h₃⟩ := e.miss hpq hpr hqr hp hq hr
  have h₄ := e.sign hpq hp hq h₁ h₂
  obtain ⟨hap,har⟩ := mem_inter.mp ha
  obtain ⟨hbq,hbr⟩ := mem_inter.mp hb
  rw [e.sign hpr.symm har hap h₃ h₁,e.sign hqr.symm hbr hbq h₃ h₂]
  have aux (x) : code7 Hᵀ r q x = code7 Hᵀ r p x * code7 Hᵀ p q x := by
    unfold code7
    field_simp [lnz7 e.mat.transpose]
  rw [aux i,aux t,h₄]
  field_simp [cnz7 e.mat.transpose]

private lemma Design.impossible (e : Design H) : False := by
  obtain ⟨p,q,t,hpq,hpt,hqt,he⟩ := card_eq_three.mp (e.row 0)
  have hp := line_mem.mp (show p ∈ line H 0 by rw [he]; simp)
  have hq := line_mem.mp (show q ∈ line H 0 by rw [he]; simp)
  have ht := line_mem.mp (show t ∈ line H 0 by rw [he]; simp)
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (line H 0)ᶜ.card by rw [card_compl,e.row,ZMod.card]; decide)
  have hn : 0 ∉ src H r := fun h => mem_compl.mp hr (line_mem.mpr h)
  have pick (u) (hu : 0 ∈ src H u) : (src H u ∩ src H r).Nonempty :=
    card_pos.mp (by rw [e.join (show u ≠ r from fun h => hn (h ▸ hu))]; decide)
  obtain ⟨a,ha⟩ := pick p hp
  obtain ⟨b,hb⟩ := pick q hq
  obtain ⟨c,hc⟩ := pick t ht
  apply mul_ne_zero ne_two_k7 (div_ne_zero (cnz7 e.mat.transpose r p a) (cnz7 e.mat.transpose r p 0))
  linear_combination e.triangle hpq hp hq hn ha hb + e.triangle hpt hp ht hn ha hc -
    e.triangle hqt hq ht hn hb hc

private lemma Full.dense (e : Full H) : ∃ q, Dense H q := by
  by_contra hn
  have f := e.flat hn
  rcases (f.biclique 0).2 with h|h
  · exact (f.design h).impossible
  exact (f.inv.design (q:=0) (by rw [f.src_inv,card_compl,h,ZMod.card])).impossible



private noncomputable def V (H : Matrix (ZMod 7) (ZMod 7) ℂ) (q i r : ZMod 7) : ℝ :=
  wt H i r - wt H i q

private lemma edge_iff : Edge H q i j ↔ i ≠ j ∧ ∀ r, V H q j r ≤ V H q i r := by
  rw [Edge,floor_mem]
  simp only [gap,V]
  exact and_congr_right fun _ => forall_congr' fun _ => by constructor <;> intro h <;> linarith

private lemma Edge.le (e : Edge H q i j) (s) : V H q j s ≤ V H q i s :=
  (edge_iff.mp e).2 s

private lemma Edge.equal (e : Edge H q i j) : s ∈ floorSet H i j ↔ V H q i s = V H q j s := by
  have h := floor_mem.mp e.2
  rw [floor_mem]
  simp only [V,gap] at *
  constructor
  · intro he
    linarith [he q,h s]
  intro he t
  linarith [h t]

private lemma Edge.other (e : Edge H q i j) (h : CHad H) :
    ∃ s, s ≠ q ∧ V H q i s = V H q j s := by
  obtain ⟨r,hr,s,hs,hrs⟩ := one_lt_card.mp (floor_bound h i j)
  by_cases he : r = q
  · exact ⟨s,by grind only,e.equal.mp hs⟩
  exact ⟨r,he,e.equal.mp hr⟩

private lemma Full.twice (e : Full H) (h : V H q j s < V H q i s) :
    ∃ r t, r ≠ t ∧ V H q j r < V H q i r ∧ V H q j t < V H q i t := by
  have aux (r) (hr : r ∈ floorSet H j i) : V H q j r < V H q i r := by
    have := floor_mem.mp hr s
    simp only [V,gap] at *
    linarith
  obtain ⟨r,hr,t,ht,hrt⟩ := one_lt_card.mp (floor_bound e.mat j i)
  exact ⟨r,t,hrt,aux _ hr,aux _ ht⟩

private lemma Full.repeat_down (e : Full H) (q i s) :
    ∃ t, t ≠ i ∧ V H q t s ≤ V H q i s := by
  obtain ⟨t,ht,hh⟩ := wt_extreme e.mat i i q s
  exact ⟨t,ht,by unfold V; linarith⟩

private lemma Full.repeat_up (e : Full H) (q i s) :
    ∃ t, t ≠ i ∧ V H q i s ≤ V H q t s := by
  obtain ⟨t,ht,hh⟩ := wt_extreme e.mat i i s q
  exact ⟨t,ht,by unfold V; linarith⟩

private lemma Full.below (e : Full H) (h : ∀ t, V H q i s = V H q t s) : s = q := by
  apply e.cols
  funext t
  rw [wt_transpose,wt_transpose]
  have hh := (h t).symm.trans (h 0)
  simp only [V,wt,e.mat.row0] at hh
  unfold wt
  linarith

private lemma thin_equal (e : (i,j) ∈ thin H q) (hs : s ≠ q)
    (h : V H q i s = V H q j s) : floorSet H i j = {q,s} := by
  obtain ⟨he,hc⟩ := thin_mem.mp e
  symm
  apply eq_of_subset_of_card_le (insert_subset he.2 (singleton_subset_iff.mpr (he.equal.mpr h)))
  rw [card_eq_two.mpr ⟨q,s,hs.symm,rfl⟩,hc]

private lemma thin_sign (e : Full H) (h : (i,j) ∈ thin H q) (hs : s ≠ q)
    (he : V H q i s = V H q j s) :
    code7 Hᵀ q s i = -code7 Hᵀ q s j :=
  Six.pair_neg e.mat.transpose hs.symm (thin_equal h hs he)

private def Anchor (H : Matrix (ZMod 7) (ZMod 7) ℂ) (q i : ZMod 7) : Prop :=
  ∀ j, j ≠ i → Edge H q j i

private def trio (a b c : ZMod 7) : Finset (ZMod 7) := {a,b,c}

private def across7 (S : Finset (ZMod 7)) := Sᶜ ×ˢ S

private structure Triple (H : Matrix (ZMod 7) (ZMod 7) ℂ) (q a b c : ZMod 7) : Prop
    extends Dense H q where
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  noMin : ∀ x, ¬Anchor H q x
  manyAcross : across7 (trio a b c) ⊆ edges H q ∨
    (across7 (trio a b c) \ thin H q).card ≤ 2

private lemma Triple.swap (f : Triple H q a b c) : Triple H q b a c := by
  refine ⟨f.toDense,f.ab.symm,f.bc,f.ac,f.noMin,?_⟩
  rw [show trio b a c = trio a b c by simp [trio,insert_comm]]
  exact f.manyAcross

private lemma Triple.flip (f : Triple H q a b c) : Triple H q a c b := by
  refine ⟨f.toDense,f.ac,f.ab,f.bc.symm,f.noMin,?_⟩
  rw [show trio a c b = trio a b c from congrArg (insert a) (pair_comm _ _)]
  exact f.manyAcross

private def Skip (H : Matrix (ZMod 7) (ZMod 7) ℂ) (q : ZMod 7) (S : Finset (ZMod 7))
    (i j : ZMod 7) := i ∉ S ∧ j ∈ S ∧ ¬Edge H q i j

private lemma Skip.mem {S : Finset (ZMod 7)} (e : Skip H q S i j) :
    (i,j) ∈ across7 S \ thin H q :=
  mem_sdiff.mpr ⟨mem_product.mpr ⟨mem_compl.mpr e.1,e.2.1⟩,
    fun hh => e.2.2 (thin_mem.mp hh).1⟩

private lemma Triple.bound (f : Triple H q a b c) (h : Skip H q (trio a b c) i j) :
    (across7 (trio a b c) \ thin H q).card ≤ 2 := by
  rcases f.manyAcross with he|he
  · exact (h.2.2 (edge_mem.mp (he (mem_sdiff.mp h.mem).1))).elim
  exact he

private lemma Triple.force (f : Triple H q a b c)
    (h : Skip H q (trio a b c) i j)
    (h' : (k,l) ∈ across7 (trio a b c) \ thin H q)
    (hne : (i,j) ≠ (k,l)) (hx : s ∉ trio a b c) (hy : t ∈ trio a b c)
    (h₁ : (s,t) ≠ (i,j)) (h₂ : (s,t) ≠ (k,l)) : (s,t) ∈ thin H q := by
  have he : ({(i,j),(k,l)} : Finset _) = across7 (trio a b c) \ thin H q := by
    apply eq_of_subset_of_card_le (insert_subset h.mem (singleton_subset_iff.mpr h'))
    rw [card_eq_two.mpr ⟨_,_,hne,rfl⟩]
    exact f.bound h
  by_contra hn
  have hh : (s,t) ∈ across7 (trio a b c) \ thin H q :=
    mem_sdiff.mpr ⟨mem_product.mpr ⟨mem_compl.mpr hx,hy⟩,hn⟩
  simp [← he,h₁,h₂] at hh

private lemma Triple.lower (f : Triple H q a b c) (hi : i ∉ trio a b c) :
    Edge H q i a ∨ Edge H q i b ∨ Edge H q i c := by
  by_contra! hn
  have h₁ : Skip H q (trio a b c) i a := ⟨hi,by simp [trio],hn.1⟩
  have h₂ : Skip H q (trio a b c) i b := ⟨hi,by simp [trio],hn.2.1⟩
  exact hn.2.2 (thin_mem.mp (f.force h₁ h₂.mem (by simp [f.ab]) hi
    (show c ∈ trio a b c by simp [trio]) (by simp [f.ac.symm]) (by simp [f.bc.symm]))).1



private def Dip (H : Matrix (ZMod 7) (ZMod 7) ℂ) (q a b c s : ZMod 7) : Prop :=
  V H q a s < V H q b s ∧ V H q a s < V H q c s

private lemma Triple.dip (f : Triple H q a b c) (h : Dip H q a b c s) :
    ∃ t ∉ trio a b c, Skip H q (trio a b c) t b ∧ Skip H q (trio a b c) t c ∧
      (t,a) ∈ thin H q ∧ V H q t s = V H q a s := by
  obtain ⟨t,ht,hh⟩ := f.toFull.repeat_down q a s
  have h₁ := h.1
  have h₂ := h.2
  have hout : t ∉ trio a b c := by
    simp only [trio,mem_insert,mem_singleton]
    grind only
  have hb : Skip H q (trio a b c) t b :=
    ⟨hout,by simp [trio],fun he => h₁.not_ge ((he.le _).trans hh)⟩
  have hc : Skip H q (trio a b c) t c :=
    ⟨hout,by simp [trio],fun he => h₂.not_ge ((he.le _).trans hh)⟩
  have ha := f.force hb hc.mem (by simp [f.bc]) hout (show a ∈ trio a b c by simp [trio])
    (by simp [f.ab]) (by simp [f.ac])
  exact ⟨t,hout,hb,hc,ha,le_antisymm hh ((thin_mem.mp ha).1.le _)⟩

private lemma Triple.dip_unique (f : Triple H q a b c)
    (h : Dip H q a b c s) (h' : Dip H q a b c r) : s = r := by
  obtain ⟨t,_,ht,hc,ha,he⟩ := f.dip h
  obtain ⟨u,hu,hb,_,_,hf⟩ := f.dip h'
  have hut : u = t := by
    by_contra hn
    exact hb.2.2 (thin_mem.mp (f.force ht hc.mem (by simp [f.bc]) hu hb.2.1
      (by simp [hn]) (by simp [hn]))).1
  subst u
  have hn (v) (hv : Dip H q a b c v) : v ≠ q := by
    rintro rfl
    simpa [V] using hv.1
  have hs := (thin_mem.mp ha).1.equal.mpr he
  rw [thin_equal ha (hn _ h') hf,mem_insert,mem_singleton] at hs
  exact hs.resolve_left (hn _ h)

private lemma Triple.dip_banned (f : Triple H q a b c)
    (h : Dip H q a b c s) (h' : Dip H q b a c r) : False := by
  obtain ⟨_,_,ht,hc,-⟩ := f.dip h
  obtain ⟨u,hu,hb,-⟩ := f.swap.dip h'
  rw [show trio b a c = trio a b c by simp [trio,insert_comm]] at hu
  exact hb.2.2 (thin_mem.mp (f.force ht hc.mem (by simp [f.bc]) hu
    (show a ∈ trio a b c by simp [trio]) (by simp [f.ab]) (by simp [f.ac]))).1

private def Heads (H : Matrix (ZMod 7) (ZMod 7) ℂ) (q a b c s : ZMod 7) : Prop :=
  V H q b s < V H q a s ∧ V H q c s < V H q a s

private noncomputable def headSet (H : Matrix (ZMod 7) (ZMod 7) ℂ) (q a b c : ZMod 7) :=
  open Classical in univ.filter fun s => Heads H q a b c s

private lemma head_mem : s ∈ headSet H q a b c ↔ Heads H q a b c s := by simp [headSet]

private lemma head_flip : headSet H q a c b = headSet H q a b c := by
  ext s; rw [head_mem,head_mem]; exact and_comm

private lemma not_head (H : Matrix (ZMod 7) (ZMod 7) ℂ) (q a b c) : q ∉ headSet H q a b c := by
  simp [head_mem,Heads,V]

private lemma Triple.more (f : Triple H q a b c) :
    ∃ s, V H q b s < V H q a s ∨ V H q c s < V H q a s := by
  by_contra! hn
  apply f.noMin a
  intro t ht
  rw [edge_iff]
  refine ⟨ht,fun s => ?_⟩
  have hh := hn s
  by_cases hv : t ∈ trio a b c
  · simp only [trio,mem_insert,mem_singleton] at hv
    grind only
  rcases f.lower hv with h|h|h
  · exact h.le s
  · exact hh.1.trans (h.le _)
  exact hh.2.trans (h.le _)

private lemma Triple.no_single (f : Triple H q a b c)
    (h : V H q b s < V H q a s) : 2 ≤ (headSet H q a b c).card := by
  obtain ⟨u,v,hu,h₁,h₂⟩ := f.toFull.twice h
  have aux (t) (ht : V H q b t < V H q a t)
      (hn : t ∉ headSet H q a b c) : Dip H q b a c t := by
    simp only [head_mem,Heads,ht,true_and,not_lt] at hn
    exact ⟨ht,ht.trans_le hn⟩
  by_cases e : u ∈ headSet H q a b c ∧ v ∈ headSet H q a b c
  · exact one_lt_card.mpr ⟨u,e.1,v,e.2,hu⟩
  have he : ∃ r, Dip H q b a c r ∧ ∃ w, V H q c w < V H q a w := by
    have hd : ¬(Dip H q b a c u ∧ Dip H q b a c v) :=
      fun h => hu (f.swap.dip_unique h.1 h.2)
    have hr : ∃ r, Dip H q b a c r := by
      by_contra! hh
      exact e ⟨Classical.byContradiction fun h => hh _ (aux u h₁ h),
        Classical.byContradiction fun h => hh _ (aux v h₂ h)⟩
    have hw : ∃ w, V H q c w < V H q a w := by
      by_contra! hn
      exact hd ⟨⟨h₁,h₁.trans_le (hn _)⟩,⟨h₂,h₂.trans_le (hn _)⟩⟩
    exact ⟨_,hr.choose_spec,hw⟩
  obtain ⟨r,hr,w,hw⟩ := he
  obtain ⟨x,y,hxy,hx,hy⟩ := f.toFull.twice hw
  have hz (t) (ht : V H q c t < V H q a t) : t ∈ headSet H q a b c := by
    rw [head_mem]
    refine ⟨lt_of_not_ge fun h => ?_,ht⟩
    exact f.swap.flip.dip_banned (s:=r) ⟨hr.2,hr.1⟩ (r:=t) ⟨ht.trans_le h,ht⟩
  exact one_lt_card.mpr ⟨x,hz _ hx,y,hz _ hy,hxy⟩

private lemma Triple.two_heads (f : Triple H q a b c) : 2 ≤ (headSet H q a b c).card := by
  obtain ⟨s,hs|hs⟩ := f.more
  · exact f.no_single hs
  rw [← head_flip]
  exact f.flip.no_single hs



private lemma head_disj (H : Matrix (ZMod 7) (ZMod 7) ℂ) (q a b c) :
    Disjoint (headSet H q a b c) (headSet H q b a c) :=
  disjoint_left.mpr fun _ h h' => (head_mem.mp h).1.not_ge (head_mem.mp h').1.le

private lemma Triple.partition (e : Triple H q a b c) :
    (headSet H q a b c).card = 2 ∧
    headSet H q a b c ∪ (headSet H q b a c ∪ headSet H q c a b) = univ.erase q := by
  have hd : Disjoint (headSet H q b a c) (headSet H q c a b) := by
    rw [← head_flip (b:=a) (c:=c),← head_flip (b:=a) (c:=b)]
    exact head_disj _ _ _ _ _
  have he : Disjoint (headSet H q a b c) (headSet H q b a c ∪ headSet H q c a b) := by
    rw [disjoint_union_right]
    exact ⟨head_disj _ _ _ _ _,by rw [← head_flip (b:=b) (c:=c)]; exact head_disj _ _ _ _ _⟩
  have hsub : headSet H q a b c ∪ (headSet H q b a c ∪ headSet H q c a b) ⊆ univ.erase q := by
    apply subset_erase.mpr
    simp [not_head]
  have h := card_le_card hsub
  have ha := e.two_heads
  have hb := e.swap.two_heads
  have hc := e.flip.swap.two_heads
  rw [card_union_of_disjoint he,card_union_of_disjoint hd,card_erase_of_mem (mem_univ q),
    card_univ,ZMod.card] at h
  refine ⟨by omega,eq_of_subset_of_card_le hsub ?_⟩
  rw [card_union_of_disjoint he,card_union_of_disjoint hd,card_erase_of_mem (mem_univ q),
    card_univ,ZMod.card]
  omega

private lemma Triple.cover (e : Triple H q a b c) (hs : s ≠ q) :
    Heads H q a b c s ∨ Heads H q b a c s ∨ Heads H q c a b s := by
  have he : s ∈ univ.erase q := mem_erase.mpr ⟨hs,mem_univ _⟩
  rwa [← e.partition.2,mem_union,mem_union,head_mem,head_mem,head_mem] at he



private lemma floor_top (H : Matrix (ZMod 7) (ZMod 7) ℂ) (q s x) :
    x ∈ floorSet Hᵀ q s ↔ ∀ y, V H q y s ≤ V H q x s := by
  simp only [floor_mem,gap,wt_transpose,V]
  exact forall_congr' fun y => by constructor <;> intro h <;> linarith

private lemma floor_bottom (H : Matrix (ZMod 7) (ZMod 7) ℂ) (q s x) :
    x ∈ floorSet Hᵀ s q ↔ ∀ y, V H q x s ≤ V H q y s := by
  simp only [floor_mem,gap,wt_transpose,V]

private lemma no_star (e : Full H) (hs : s ≠ q) {F : Finset (ZMod 7)}
    (ha : a ∉ F) (h₂ : 2 ≤ F.card) (h₄ : F.card ≤ 4)
    (hf : floorSet Hᵀ q s = insert a F)
    (hh : ∀ x ∈ F, code7 Hᵀ q s x = -code7 Hᵀ q s a) : False := by
  have he (x) : code7 Hᵀ s q x = (code7 Hᵀ q s x)⁻¹ := by simp [code7]
  have hu := low_sum7 e.mat.transpose q s hs.symm
  rw [hf,sum_insert ha,sum_eq_card_nsmul (b:=-code7 Hᵀ s q a) (fun x hx => by
    rw [he,hh x hx,he,inv_neg]),nsmul_eq_mul] at hu
  have hn : (↑F.card : k7) - 1 ≠ 0 := by
    have hh : F.card = 2 ∨ F.card = 3 ∨ F.card = 4 := by omega
    rcases hh with h|h|h <;> rw [h,Nat.cast_ofNat]
    · norm_num
    · convert ne_two_k7 using 1; ring
    convert ne_three_k7 using 1; ring
  apply mul_ne_zero hn (cnz7 e.mat.transpose s q a)
  linear_combination -hu

private structure Segment (H : Matrix (ZMod 7) (ZMod 7) ℂ)
    (q a b c s t : ZMod 7) : Prop extends Triple H q a b c where
  st : s ≠ t
  eq : headSet H q a b c = {s,t}

private lemma Triple.seg (f : Triple H q a b c) : ∃ s t, Segment H q a b c s t := by
  obtain ⟨s,t,hst,he⟩ := card_eq_two.mp f.partition.1
  exact ⟨s,t,f,hst,he⟩

private lemma Segment.turn (f : Segment H q a b c s t) : Segment H q a b c t s :=
  ⟨f.toTriple,f.st.symm,f.eq.trans (pair_comm _ _)⟩

private lemma Segment.head (f : Segment H q a b c s t) : Heads H q a b c s :=
  head_mem.mp (by rw [f.eq]; simp)

private lemma Segment.ne (f : Segment H q a b c s t) : s ≠ q :=
  by
    intro h
    have hh := head_mem.mpr f.head
    rw [h] at hh
    exact not_head H q a b c hh

private lemma Segment.either (f : Segment H q a b c s t) (hr : Heads H q a b c r) :
    r = s ∨ r = t := by simpa only [f.eq,mem_insert,mem_singleton] using head_mem.mpr hr

private def Meets (H : Matrix (ZMod 7) (ZMod 7) ℂ) (q a s t x : ZMod 7) : Prop :=
  V H q x s = V H q a s ∨ V H q x t = V H q a t

private lemma Segment.meet (f : Segment H q a b c s t)
    (ha : Edge H q x a) (hb : Edge H q x b) (hc : Edge H q x c) :
    Meets H q a s t x := by
  obtain ⟨r,hr,he⟩ := ha.other f.mat
  have h : Heads H q a b c r := by
    rcases f.toTriple.cover hr with h|h|h
    · exact h
    · exact ((hb.le r).not_gt (he.symm ▸ h.1)).elim
    exact ((hc.le r).not_gt (he.symm ▸ h.1)).elim
  rcases f.either h with rfl|rfl
  · exact .inl he
  exact .inr he

private def outside3 (a b c : ZMod 7) := (trio a b c)ᶜ

private lemma Triple.out_card (f : Triple H q a b c) : (outside3 a b c).card = 4 := by
  rw [outside3,card_compl,ZMod.card,trio,card_eq_three.mpr ⟨a,b,c,f.ab,f.ac,f.bc,rfl⟩]

private structure Band (H : Matrix (ZMod 7) (ZMod 7) ℂ)
    (q a b c s t : ZMod 7) (F : Finset (ZMod 7)) : Prop extends Segment H q a b c s t where
  sub : F ⊆ outside3 a b c
  two : 2 ≤ F.card
  edges : ∀ x ∈ F, Edge H q x a
  meets : ∀ x ∈ F, Meets H q a s t x
  under : ∀ x ∉ insert a F, V H q x s < V H q a s ∧ V H q x t < V H q a t

variable {F : Finset (ZMod 7)}

private lemma Band.turn (f : Band H q a b c s t F) : Band H q a b c t s F :=
  ⟨f.toSegment.turn,f.sub,f.two,f.edges,fun x hx => Or.symm (f.meets x hx),
    fun x hx => (f.under x hx).symm⟩

private lemma Band.cap (f : Band H q a b c s t F) : F.card ≤ 4 :=
  (card_le_card f.sub).trans_eq f.toTriple.out_card

private def Plateau (H : Matrix (ZMod 7) (ZMod 7) ℂ) (q a s : ZMod 7) (F : Finset (ZMod 7)) :=
  ∀ x ∈ F, V H q x s = V H q a s

private lemma Band.flat (f : Band H q a b c s t F) (h : Plateau H q a s F) :
    floorSet Hᵀ q s = insert a F := by
  have he (x) (hx : x ∈ insert a F) : V H q x s = V H q a s := by
    rcases mem_insert.mp hx with rfl|hx
    · rfl
    exact h _ hx
  ext x
  rw [floor_top]
  constructor
  · exact fun hh => Classical.byContradiction fun hn => (f.under _ hn).1.not_ge (hh _)
  intro hx y
  rw [he x hx]
  by_cases hy : y ∈ insert a F
  · exact (he _ hy).le
  exact (f.under _ hy).1.le

private lemma Band.defect (f : Band H q a b c s t F) (h : Plateau H q a s F) :
    ∃ x ∈ F, (x,a) ∉ thin H q := by
  by_contra! hn
  exact no_star f.toFull f.toSegment.ne (fun ha => (f.edges _ ha).1 rfl) f.two f.cap (f.flat h)
    (fun x hx => thin_sign f.toFull (hn _ hx) f.toSegment.ne (h _ hx))

private lemma Band.peak (f : Band H q a b c s t F) (h : ¬Plateau H q a s F)
    (x) (hx : x ∈ floorSet Hᵀ q s) : x ∈ F ∧ V H q a s < V H q x s := by
  unfold Plateau at h
  push Not at h
  obtain ⟨y,hy,he⟩ := h
  have hh := ((f.edges y hy).le s).lt_of_ne he.symm
  have ht := hh.trans_le (floor_top H q s x |>.mp hx y)
  refine ⟨Classical.byContradiction fun hn => ?_,ht⟩
  exact ht.not_ge (f.under x (by simp [hn,show x ≠ a by rintro rfl; exact ht.false])).1.le



private lemma Band.partition (f : Band H q a b c s t F) (h : ¬Plateau H q a s F)
    (h' : ¬Plateau H q a t F) :
    F = floorSet Hᵀ q s ∪ floorSet Hᵀ q t ∧ F.card = 4 := by
  have hd : Disjoint (floorSet Hᵀ q s) (floorSet Hᵀ q t) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨hf,h₁⟩ := f.peak h x hx
    have h₂ := (f.turn.peak h' x hy).2
    exact (f.meets x hf).elim h₁.ne' h₂.ne'
  have hsub : floorSet Hᵀ q s ∪ floorSet Hᵀ q t ⊆ F :=
    union_subset (fun u hu => (f.peak h u hu).1) (fun u hu => (f.turn.peak h' u hu).1)
  have he : 4 ≤ (floorSet Hᵀ q s ∪ floorSet Hᵀ q t).card := by
    rw [card_union_of_disjoint hd]
    exact Nat.add_le_add (floor_bound f.mat.transpose _ _) (floor_bound f.mat.transpose _ _)
  exact ⟨(eq_of_subset_of_card_le hsub (f.cap.trans he)).symm,
    le_antisymm f.cap (he.trans (card_le_card hsub))⟩

private lemma Band.aligned (f : Band H q a b c s t F) (h : ¬Plateau H q a s F)
    (h' : ¬Plateau H q a t F) (hi : i ∈ F) (hj : j ∈ F) (he : Edge H q i j) :
    V H q i s = V H q j s := by
  by_contra hn
  have ht := (he.le s).lt_of_ne (Ne.symm hn)
  have hv := (f.edges j hj).le s
  have ha := (f.meets i hi).resolve_left (hv.trans_lt ht).ne'
  have hb := (he.le t).trans_eq ha
  have hh := (f.partition h h').1
  rw [hh,mem_union] at hj
  rcases hj with hy|hy
  · exact ht.not_ge ((floor_top _ _ _ _).mp hy i)
  exact (f.turn.peak h' j hy).2.not_ge hb

private lemma Band.plateau (f : Band H q a b c s t F) (hc : F.card < 4) :
    Plateau H q a s F ∨ Plateau H q a t F :=
  or_iff_not_imp_left.mpr fun h => Classical.byContradiction fun h' =>
    hc.ne (f.partition h h').2

private lemma Band.full (f : Band H q a b c s t F)
    (hf : F = outside3 a b c) (he : Plateau H q a s F) :
    V H q b s = V H q c s ∧ ∀ x, x ≠ b → x ≠ c → V H q x s = V H q a s := by
  have aux (x) (hb : x ≠ b) (hc : x ≠ c) : V H q x s = V H q a s := by
    by_cases ha : x = a
    · rw [ha]
    exact he x (by simp [hf,outside3,trio,ha,hb,hc])
  refine ⟨?_,aux⟩
  obtain ⟨x,hx,hu⟩ := f.toFull.repeat_down q b s
  obtain ⟨y,hy,hv⟩ := f.toFull.repeat_down q c s
  have h₁ := f.toSegment.head.1
  have h₂ := f.toSegment.head.2
  have hb : x = c := Classical.byContradiction fun hn => h₁.not_ge ((aux x hx hn).ge.trans hu)
  have hc : y = b := Classical.byContradiction fun hn => h₂.not_ge ((aux y hn hy).ge.trans hv)
  rw [hb] at hu
  rw [hc] at hv
  exact le_antisymm hv hu



private def Flag (H : Matrix (ZMod 7) (ZMod 7) ℂ) (q a b c : ZMod 7) : Prop :=
  ∃ s, Heads H q a b c s ∧ V H q b s = V H q c s ∧
    ∀ x, x ≠ b → x ≠ c → V H q x s = V H q a s

private lemma Flag.flip (h : Flag H q a b c) : Flag H q a c b := by
  obtain ⟨s,h₁,h₂,h₃⟩ := h
  exact ⟨s,⟨h₁.2,h₁.1⟩,h₂.symm,fun x hc hb => h₃ x hb hc⟩

private lemma Triple.unique_flag (e : Triple H q a b c) (h : Flag H q a b c) (h' : Flag H q b a c) :
    False := by
  obtain ⟨s,⟨hs,-⟩,hs',hu⟩ := h
  obtain ⟨t,⟨ht,-⟩,ht',hv⟩ := h'
  obtain ⟨x,hx,he⟩ := e.toFull.repeat_up t a s
  have h₁ : V H q x s - V H q x t ≥ V H q a s - V H q a t := by
    unfold V at he ⊢
    linarith
  by_cases hb : x = b
  · rw [hb] at h₁
    linarith
  by_cases hc : x = c
  · rw [hc,← hs',← ht'] at h₁
    linarith
  rw [hu x hb hc,hv x hx hc] at h₁
  linarith

private lemma Band.no_flag (f : Band H q a b c s t (outside3 a b c))
    (hn : ¬Flag H q a b c) : ¬Plateau H q a s (outside3 a b c) :=
  fun h => hn ⟨s,f.toSegment.head,f.full rfl h⟩

private def Complete3 (H : Matrix (ZMod 7) (ZMod 7) ℂ) (q a b c : ZMod 7) : Prop :=
  across7 (trio a b c) ⊆ edges H q

private lemma Complete3.swap (h : Complete3 H q a b c) : Complete3 H q b a c := by
  unfold Complete3
  rw [show trio b a c = trio a b c by simp [trio,insert_comm]]
  exact h

private lemma Complete3.flip (h : Complete3 H q a b c) : Complete3 H q a c b := by
  unfold Complete3
  rw [show trio a c b = trio a b c from congrArg (insert a) (pair_comm _ _)]
  exact h

private lemma Segment.band (e : Segment H q a b c s t) (h : Complete3 H q a b c) :
    Band H q a b c s t (outside3 a b c) := by
  have aux (x) (hx : x ∈ outside3 a b c) (y) (hy : y ∈ trio a b c) : Edge H q x y :=
    edge_mem.mp (h (mem_product.mpr ⟨hx,hy⟩))
  refine ⟨e,Subset.rfl,by rw [e.toTriple.out_card]; decide,
    fun x hx => aux x hx a (by simp [trio]),?_,?_⟩
  · intro x hx
    exact e.meet (aux x hx _ (by simp [trio])) (aux x hx _ (by simp [trio]))
      (aux x hx _ (by simp [trio]))
  intro x hx
  simp only [outside3,trio,mem_insert,mem_compl,mem_singleton] at hx
  rcases (show x = b ∨ x = c by tauto) with rfl|rfl
  · exact ⟨e.head.1,e.turn.head.1⟩
  exact ⟨e.head.2,e.turn.head.2⟩

private lemma Triple.internal (e : Triple H q a b c) (hi : i ∈ trio a b c)
    (hj : j ∈ trio a b c) : ¬ Edge H q i j := by
  intro h
  obtain ⟨s,t,f⟩ := e.seg
  obtain ⟨u,v,g⟩ := e.swap.seg
  obtain ⟨r,w,k⟩ := e.flip.swap.seg
  have h₁ := f.head
  have h₂ := g.head
  have h₃ := k.head
  have h₄ := h.le s
  have h₅ := h.le u
  have h₆ := h.le r
  have hn := h.1
  simp only [trio,mem_insert,mem_singleton] at hi hj
  unfold Heads at h₁ h₂ h₃
  grind only

private lemma Triple.internal_edge (e : Triple H q a b c) (h : Complete3 H q a b c) :
    ∃ i ∈ outside3 a b c, ∃ j ∈ outside3 a b c, Edge H q i j := by
  by_contra! hn
  have hs : edges H q ⊆ across7 (trio a b c) := by
    rintro ⟨i,j⟩ h₁
    have he := edge_mem.mp h₁
    by_cases hi : i ∈ trio a b c
    · by_cases hj : j ∈ trio a b c
      · exact (e.internal hi hj he).elim
      exact (e.toFull.asym he (edge_mem.mp (h (mem_product.mpr ⟨mem_compl.mpr hj,hi⟩)))).elim
    by_cases hj : j ∈ trio a b c
    · exact mem_product.mpr ⟨mem_compl.mpr hi,hj⟩
    exact (hn i (mem_compl.mpr hi) j (mem_compl.mpr hj) he).elim
  have hh := e.many.trans (card_le_card hs)
  rw [across7,card_product,card_compl,ZMod.card,trio,
    card_eq_three.mpr ⟨a,b,c,e.ab,e.ac,e.bc,rfl⟩] at hh
  contradiction

private def Same (H : Matrix (ZMod 7) (ZMod 7) ℂ) (q a b c i j : ZMod 7) : Prop :=
  ∀ s, Heads H q a b c s → V H q i s = V H q j s

private lemma Triple.agree (e : Triple H q a b c) (h : Complete3 H q a b c)
    (hi : i ∈ outside3 a b c) (hj : j ∈ outside3 a b c) (he : Edge H q i j)
    (hn : ¬Flag H q a b c) : Same H q a b c i j := by
  obtain ⟨s,t,f⟩ := e.seg
  have g := f.band h
  intro r hr
  rcases f.either hr with rfl|rfl
  · exact g.aligned (g.no_flag hn) (g.turn.no_flag hn) hi hj he
  exact g.turn.aligned (g.turn.no_flag hn) (g.no_flag hn) hi hj he

private lemma Triple.six (e : Triple H q a b c) (he : Edge H q i j)
    (ha : Edge H q j a) (hb : Edge H q i a) (hc : Edge H q i b) (hd : Edge H q i c)
    (h₁ : Same H q b a c i j) (h₂ : Same H q c a b i j) : False := by
  obtain ⟨s,t,f⟩ := e.seg
  have h₃ (r) (hr : V H q i r = V H q a r) : V H q i r = V H q j r :=
    le_antisymm (hr.trans_le (ha.le _)) (he.le _)
  have aux (r) (hr : Heads H q a b c r → V H q i r = V H q j r) :
      gap H i j r = gap H i j q := by
    have hh : V H q i r = V H q j r := by
      by_cases hh : r = q
      · simp [hh,V]
      rcases e.cover hh with h|h|h
      · exact hr h
      · exact h₁ _ h
      exact h₂ _ h
    simp only [gap,V] at hh ⊢
    linarith
  have small (s t) (_hne : s ≠ t) (hf : headSet H q a b c = {s,t})
      (hh : V H q i s = V H q j s) : False := by
    have hu := Six.equal_few e.mat (i:=i) (j:=j) (fun h => he.1 (e.rows h)) (gap H i j q) (D:=univ.erase t)
      (fun r hr => aux _ fun hx => by
        have hm := head_mem.mpr hx
        simp only [hf,mem_insert,mem_singleton] at hm
        have := (mem_erase.mp hr).1
        grind only)
    rw [card_erase_of_mem (mem_univ t),card_univ,ZMod.card] at hu
    contradiction
  rcases f.meet hb hc hd with h|h
  · exact small s t f.st f.eq (h₃ _ h)
  exact small t s f.turn.st f.turn.eq (h₃ _ h)



private lemma Triple.no_complete (e : Triple H q a b c) (h : Complete3 H q a b c) : False := by
  obtain ⟨i,hi,j,hj,he⟩ := e.internal_edge h
  have ho : outside3 b a c = outside3 a b c := by simp [outside3,trio,insert_comm]
  have hp : outside3 c a b = outside3 a b c := by
    ext x
    simp only [outside3,trio,mem_compl,mem_insert,mem_singleton]
    tauto
  have li (x) (hx : x ∈ trio a b c) : Edge H q i x :=
    edge_mem.mp (h (mem_product.mpr ⟨hi,hx⟩))
  have lj (x) (hx : x ∈ trio a b c) : Edge H q j x :=
    edge_mem.mp (h (mem_product.mpr ⟨hj,hx⟩))
  have hb := e.swap.agree h.swap (i:=i) (j:=j) (by rwa [ho]) (by rwa [ho]) he
  have hc := e.flip.swap.agree h.flip.swap (i:=i) (j:=j) (by rwa [hp]) (by rwa [hp]) he
  have ha := e.agree h hi hj he
  have h₁ : a ∈ trio a b c := by simp [trio]
  have h₂ : b ∈ trio a b c := by simp [trio]
  have h₃ : c ∈ trio a b c := by simp [trio]
  by_cases h₄ : Flag H q b a c
  · have h₅ := ha (fun h => e.unique_flag h h₄)
    have h₆ := hc (fun h => e.swap.flip.unique_flag h₄.flip h.flip)
    exact e.swap.six he (lj _ h₂) (li _ h₂) (li _ h₁) (li _ h₃) h₅
      (fun r hr => h₆ r ⟨hr.2,hr.1⟩)
  by_cases h₅ : Flag H q c a b
  · have h₆ := ha (fun h => e.flip.unique_flag h.flip h₅)
    exact e.flip.swap.six he (lj _ h₃) (li _ h₃) (li _ h₁) (li _ h₂)
      (fun r hr => h₆ r ⟨hr.2,hr.1⟩) (fun r hr => hb h₄ r ⟨hr.2,hr.1⟩)
  exact e.six he (lj _ h₁) (li _ h₁) (li _ h₂) (li _ h₃) (hb h₄) (hc h₅)



private lemma trio_swap (a b c) : trio b a c = trio a b c := by simp [trio,insert_comm]
private lemma trio_flip (a b c) : trio a c b = trio a b c := congrArg (insert a) (pair_comm _ _)

private lemma Triple.guard (e : Triple H q a b c) (hi : i ∉ trio a b c)
    (hb : (i,b) ∈ thin H q) (hc : (i,c) ∈ thin H q)
    (hall : ∀ x ∉ trio a b c, x ≠ i → Edge H q x a)
    (hs : Heads H q a b c s) : V H q i s ≠ V H q b s := by
  intro he
  have hi' := hi
  simp only [trio,mem_insert,mem_singleton,not_or] at hi'
  have hl := (thin_mem.mp hc).1.le s
  have hv (x) (hi : x ≠ i) (hb : x ≠ b) (hc : x ≠ c) : V H q b s < V H q x s := by
    by_cases h : x = a
    · rw [h]; exact hs.1
    exact hs.1.trans_le ((hall _ (by simp [trio,h,hb,hc]) hi).le s)
  have hz : V H q c s = V H q i s := by
    obtain ⟨x,hx,h⟩ := e.toFull.repeat_down q c s
    by_cases ha : x = i
    · rw [ha] at h
      exact le_antisymm hl h
    by_cases hd : x = b
    · rw [hd,← he] at h
      exact le_antisymm hl h
    exact ((hv x ha hd hx).not_ge ((h.trans hl).trans_eq he)).elim
  have hn : s ≠ q := by
    rintro rfl
    simpa [V] using hs.1
  have h₁ := thin_sign e.toFull hb hn he
  have h₂ := thin_sign e.toFull hc hn hz.symm
  have hf : floorSet Hᵀ s q = {i,b,c} := by
    ext x
    rw [floor_bottom]
    simp only [mem_insert,mem_singleton]
    constructor
    · intro hh
      by_contra! hx
      exact (hv x hx.1 hx.2.1 hx.2.2).not_ge (hh b)
    intro hx y
    by_cases hy : y = i ∨ y = b ∨ y = c
    · grind only
    simp only [not_or] at hy
    have := hv _ hy.1 hy.2.1 hy.2.2
    grind only
  have hsum := low_sum7 e.mat.transpose s q hn
  rw [hf,sum_insert (by simp [hi'.2.1,hi'.2.2]),sum_pair e.bc] at hsum
  apply cnz7 e.mat.transpose q s i
  linear_combination h₁ + h₂ - hsum

private lemma Segment.thin_meet (f : Segment H q a b c s t)
    (hi : i ∉ trio a b c) (ha : (i,a) ∈ thin H q) (hc : (i,c) ∈ thin H q)
    (hb : ∀ x ∉ trio a b c, x ≠ i → Edge H q x b) : Meets H q a s t i := by
  obtain ⟨r,hr,he⟩ := (thin_mem.mp ha).1.other f.mat
  rcases f.toTriple.cover hr with h|h|h
  · rcases f.either h with rfl|rfl
    · exact .inl he
    exact .inr he
  · rw [← trio_swap a b c] at hi hb
    exact (f.toTriple.swap.guard hi ha hc hb h he).elim
  exact ((h.1.trans_le ((thin_mem.mp hc).1.le _)).ne he.symm).elim

private lemma Segment.cross_meet (f : Segment H q a b c s t)
    (hm : Skip H q (trio a b c) u a)
    (hi : i ∉ trio a b c) (ha : Edge H q i a) : Meets H q a s t i := by
  have hne : i ≠ u := fun he => hm.2.2 (he ▸ ha)
  by_cases hb : Edge H q i b
  · by_cases hc : Edge H q i c
    · exact f.meet ha hb hc
    have hh : Skip H q (trio a b c) i c := ⟨hi,by simp [trio],hc⟩
    have he {s t} := f.toTriple.force (s:=s) (t:=t) hm hh.mem (by simp [hne.symm])
    have f' : Segment H q a c b s t := ⟨f.toTriple.flip,f.st,head_flip.trans f.eq⟩
    apply f'.thin_meet (by rwa [trio_flip])
    · exact he hi (by simp [trio]) (by simp [hne]) (by simp [f.ac])
    · exact he hi (by simp [trio]) (by simp [hne]) (by simp [f.bc])
    intro x hx h
    rw [trio_flip] at hx
    exact (thin_mem.mp (he hx (by simp [trio]) (by simp [f.ac.symm]) (by simp [h]))).1
  have hh : Skip H q (trio a b c) i b := ⟨hi,by simp [trio],hb⟩
  have he {s t} := f.toTriple.force (s:=s) (t:=t) hm hh.mem (by simp [hne.symm])
  apply f.thin_meet hi
  · exact he hi (by simp [trio]) (by simp [hne]) (by simp [f.ab])
  · exact he hi (by simp [trio]) (by simp [hne]) (by simp [f.bc.symm])
  intro x hx h
  exact (thin_mem.mp (he hx (by simp [trio]) (by simp [f.ab.symm]) (by simp [h]))).1

private def Controls (H : Matrix (ZMod 7) (ZMod 7) ℂ) (q a b c : ZMod 7) : Prop :=
  ∀ x ∉ trio a b c, ∀ r, V H q x r < V H q a r → Heads H q a b c r

private lemma Segment.lower (f : Segment H q a b c s t)
    (h : Controls H q a b c) (hi : i ∉ trio a b c) (ha : ¬Edge H q i a) :
    V H q i s < V H q a s ∧ V H q i t < V H q a t := by
  have hn : i ≠ a := by simp [trio] at hi; exact hi.1
  rw [edge_iff,and_iff_right hn] at ha
  push Not at ha
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,w,hvw,hv,hw⟩ := f.toFull.twice hu
  have h₁ := f.either (h i hi v hv)
  have h₂ := f.either (h i hi w hw)
  grind only



private lemma Triple.redirect (f : Triple H q a b c) (hi : i ∉ trio a b c)
    (hs : V H q i s < V H q a s) (hh : Heads H q b a c s) :
    Skip H q (trio b a c) i b ∧ Controls H q b a c := by
  have ha : Skip H q (trio a b c) i a :=
    ⟨hi,by simp [trio],fun h => hs.not_ge (h.le _)⟩
  have hb : Skip H q (trio a b c) i b :=
    ⟨hi,by simp [trio],fun h => (hs.trans hh.1).not_ge (h.le _)⟩
  have he {s t} := f.force (s:=s) (t:=t) ha hb.mem (by simp [f.ab])
  have hc := (thin_mem.mp (he hi (show c ∈ trio a b c by simp [trio])
    (by simp [f.ac.symm]) (by simp [f.bc.symm]))).1
  have hd : Dip H q c a b s := ⟨(hc.le _).trans_lt hs,hh.2⟩
  refine ⟨by rwa [trio_swap],?_⟩
  intro x hx r hr
  rw [trio_swap] at hx
  have hxi : x = i := by
    by_contra hn
    have ht := (thin_mem.mp (he hx (show b ∈ trio a b c by simp [trio])
      (by simp [hn]) (by simp [hn]))).1
    exact hr.not_ge (ht.le _)
  subst x
  have h₁ := (hc.le r).trans_lt hr
  refine ⟨lt_of_not_ge fun hv => ?_,h₁⟩
  have hs' := f.flip.swap.dip_unique hd (r:=r) ⟨h₁.trans_le hv,h₁⟩
  exact hh.1.not_ge (hs'.symm ▸ hv)

private lemma Segment.cross_band (f : Segment H q a b c s t)
    (h : Controls H q a b c) (hm : Skip H q (trio a b c) u a) :
    ∃ F, Band H q a b c s t F ∧ F.card < 4 := by
  classical
  let F := (outside3 a b c).filter fun x => Edge H q x a
  have hsub : F ⊆ outside3 a b c := filter_subset _ _
  have hu : u ∈ outside3 a b c := mem_compl.mpr hm.1
  have hout : u ∉ F := fun h => hm.2.2 (mem_filter.mp h).2
  have hlt := card_lt_card (ssubset_iff.mpr ⟨u,hout,insert_subset hu hsub⟩)
  rw [f.toTriple.out_card] at hlt
  have hh : ((outside3 a b c \ F).image (fun x => (x,a))) ⊆ across7 (trio a b c) \ thin H q := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨hx,hf⟩ := mem_sdiff.mp hx
    have hs : Skip H q (trio a b c) x a := ⟨mem_compl.mp hx,hm.2.1,
      fun h => hf (mem_filter.mpr ⟨hx,h⟩)⟩
    exact hs.mem
  have hc := (card_le_card hh).trans (f.toTriple.bound hm)
  rw [card_image_of_injective _ (show Function.Injective (fun x : ZMod 7 => (x,a)) from
    fun x y he => (Prod.mk.inj he).1),card_sdiff_of_subset hsub,f.toTriple.out_card] at hc
  have he (x) (hx : x ∈ F) := (mem_filter.mp hx).2
  refine ⟨F,⟨f,hsub,by omega,he,fun x hx =>
    f.cross_meet hm (mem_compl.mp (hsub hx)) (he _ hx),?_⟩,hlt⟩
  intro x hx
  simp only [mem_insert,not_or] at hx
  by_cases h₁ : x ∈ trio a b c
  · simp only [trio,mem_insert,mem_singleton] at h₁
    rcases h₁.resolve_left hx.1 with rfl|rfl
    · exact ⟨f.head.1,f.turn.head.1⟩
    exact ⟨f.head.2,f.turn.head.2⟩
  exact f.lower h h₁ (fun he => hx.2 (mem_filter.mpr ⟨mem_compl.mpr h₁,he⟩))

private structure Hole (H : Matrix (ZMod 7) (ZMod 7) ℂ) (q a b c u v : ZMod 7) :
    Prop extends Triple H q a b c where
  miss : Skip H q (trio a b c) u a
  vout : v ∉ trio a b c
  vup : Edge H q v a
  long : (v,a) ∉ thin H q

private lemma Triple.hole (f : Triple H q a b c) (h : Controls H q a b c)
    (hm : Skip H q (trio a b c) u a) : ∃ v, Hole H q a b c u v := by
  obtain ⟨s,t,g⟩ := f.seg
  obtain ⟨F,w,hc⟩ := g.cross_band h hm
  have hh : ∃ x ∈ F, (x,a) ∉ thin H q := by
    rcases w.plateau hc with he|he
    · exact w.defect he
    exact w.turn.defect he
  obtain ⟨v,hv,hn⟩ := hh
  exact ⟨v,f,hm,mem_compl.mp (w.sub hv),w.edges v hv,hn⟩

private lemma Triple.find_hole (f : Triple H q a b c) (hm : Skip H q (trio a b c) u a) :
    ∃ a b c u v, Hole H q a b c u v := by
  by_cases h : Controls H q a b c
  · obtain ⟨v,hv⟩ := f.hole h hm
    exact ⟨_,_,_,_,_,hv⟩
  unfold Controls at h
  push Not at h
  obtain ⟨i,hi,s,hs,hn⟩ := h
  have hs' : s ≠ q := by rintro rfl; simp [V] at hs
  rcases (f.cover hs').resolve_left hn with hb|hc
  · obtain ⟨he,h⟩ := f.redirect hi hs hb
    obtain ⟨v,hv⟩ := f.swap.hole h he
    exact ⟨_,_,_,_,_,hv⟩
  obtain ⟨he,h⟩ := f.flip.redirect (by rwa [trio_flip]) hs hc
  obtain ⟨v,hv⟩ := f.flip.swap.hole h he
  exact ⟨_,_,_,_,_,hv⟩



private lemma Hole.flip (e : Hole H q a b c u v) : Hole H q a c b u v :=
  ⟨e.toTriple.flip,by rw [trio_flip]; exact e.miss,by rw [trio_flip]; exact e.vout,e.vup,e.long⟩

private lemma Hole.force (e : Hole H q a b c u v)
    (hi : i ∉ trio a b c) (hj : j ∈ trio a b c) (he : (i = u ∨ i = v) → j ≠ a) :
    (i,j) ∈ thin H q := by
  have huv : u ≠ v := fun h => e.miss.2.2 (h.symm ▸ e.vup)
  have hv : (v,a) ∈ across7 (trio a b c) \ thin H q :=
    mem_sdiff.mpr ⟨mem_product.mpr ⟨mem_compl.mpr e.vout,e.miss.2.1⟩,e.long⟩
  apply e.toTriple.force e.miss hv (by simp [huv]) hi hj
  · exact fun h => he (.inl (Prod.mk.inj h).1) (Prod.mk.inj h).2
  exact fun h => he (.inr (Prod.mk.inj h).1) (Prod.mk.inj h).2

private lemma Hole.left (e : Hole H q a b c u v) (hi : i ∉ trio a b c) :
    (i,b) ∈ thin H q := e.force hi (by simp [trio]) (fun _ => e.ab.symm)

private lemma Hole.right (e : Hole H q a b c u v) (hi : i ∉ trio a b c) :
    (i,c) ∈ thin H q := e.force hi (by simp [trio]) (fun _ => e.ac.symm)

private lemma Hole.first (e : Hole H q a b c u v) (hi : i ∉ trio a b c) (hn : i ≠ u) :
    Edge H q i a := by
  by_cases h : i = v
  · rw [h]; exact e.vup
  exact (thin_mem.mp (e.force hi e.miss.2.1 (fun hx => by tauto))).1

private lemma Hole.band (e : Hole H q a b c u v) (f : Segment H q b a c s t) :
    Band H q b a c s t (outside3 a b c) := by
  refine ⟨f,by rw [outside3,outside3,trio_swap],
    by rw [e.toTriple.out_card]; decide,fun x hx => (thin_mem.mp (e.left (mem_compl.mp hx))).1,?_,?_⟩
  · intro x hx
    have hi := mem_compl.mp hx
    by_cases h : x = u
    · subst x
      apply f.thin_meet (by rwa [trio_swap]) (e.left hi) (e.right hi)
      intro y hy hne
      rw [trio_swap] at hy
      exact e.first hy hne
    exact f.meet (thin_mem.mp (e.left hi)).1 (e.first hi h) (thin_mem.mp (e.right hi)).1
  intro x hx
  simp only [outside3,trio,mem_insert,mem_compl,mem_singleton] at hx
  rcases (show x = a ∨ x = c by tauto) with rfl|rfl
  · exact ⟨f.head.1,f.turn.head.1⟩
  exact ⟨f.head.2,f.turn.head.2⟩

private lemma Hole.aligned (e : Hole H q a b c u v)
    (hi : i ∉ trio a b c) (hj : j ∉ trio a b c) (he : Edge H q i j) :
    Same H q b a c i j := by
  obtain ⟨s,t,f⟩ := e.toTriple.swap.seg
  have g := e.band f
  have aux {s t} (g : Band H q b a c s t (outside3 a b c)) : ¬Plateau H q b s (outside3 a b c) := by
    intro h
    obtain ⟨x,hx,hn⟩ := g.defect h
    exact hn (e.left (mem_compl.mp hx))
  intro r hr
  rcases f.either hr with rfl|rfl
  · exact g.aligned (aux g) (aux g.turn) (mem_compl.mpr hi) (mem_compl.mpr hj) he
  exact g.turn.aligned (aux g.turn) (aux g) (mem_compl.mpr hi) (mem_compl.mpr hj) he

private lemma Hole.controls (e : Hole H q a b c u v) : Controls H q a b c := by
  intro x hx r hr
  exact ⟨((thin_mem.mp (e.left hx)).1.le r).trans_lt hr,
    ((thin_mem.mp (e.right hx)).1.le r).trans_lt hr⟩

private lemma Full.equal_two (e : Full H) (h : V H q j s < V H q i s)
    (hh : ∀ r, V H q j r < V H q i r → r = s ∨ r = t) :
    V H q i s - V H q j s = V H q i t - V H q j t := by
  have aux (r) (hr : r ∈ floorSet H j i) : r ∈ ({s,t} : Finset _) := by
    rw [mem_insert,mem_singleton]
    apply hh
    have := floor_mem.mp hr s
    simp only [gap,V] at this h ⊢
    linarith
  have hs : floorSet H j i = {s,t} :=
    eq_of_subset_of_card_le (fun _ hr => aux _ hr) (card_le_two.trans (floor_bound e.mat _ _))
  have h₁ := floor_mem.mp (show s ∈ floorSet H j i by rw [hs]; simp) t
  have h₂ := floor_mem.mp (show t ∈ floorSet H j i by rw [hs]; simp) s
  simp only [gap,V] at h₁ h₂ ⊢
  linarith



private lemma Hole.unique (e : Hole H q a b c u v)
    (hi : i ∉ trio a b c) (hj : j ∉ trio a b c) (he : Edge H q i j) :
    i = v ∧ j = u := by
  have hb := e.aligned hi hj he
  have hc := e.flip.aligned (i:=i) (j:=j) (by rwa [trio_flip]) (by rwa [trio_flip]) he
  have hn : i ≠ u := by
    rintro rfl
    exact e.miss.2.2 (e.toFull.chain he (e.first hj he.1.symm)).1
  have ha := e.first hi hn
  have h₁ := (thin_mem.mp (e.left hi)).1
  have h₂ := (thin_mem.mp (e.right hi)).1
  by_cases hj' : j = u
  · subst j
    refine ⟨?_,rfl⟩
    by_contra hi'
    obtain ⟨s,t,f⟩ := e.toTriple.seg
    have hu := f.lower e.controls e.miss.1 e.miss.2.2
    have hv := e.toFull.equal_two (t:=t) hu.1 (fun r hr => f.either (e.controls _ hj _ hr))
    have hw := e.toFull.equal_two (t:=t) (hu.1.trans_le (ha.le s)) (by
      intro r hr
      have hrq : r ≠ q := by rintro rfl; simp [V] at hr
      rcases e.toTriple.cover hrq with h|h|h
      · exact f.either h
      · exact (hr.ne' (hb _ h)).elim
      exact (hr.ne' (hc _ h)).elim)
    have hs : V H q i s = V H q a s ∧ V H q i t = V H q a t := by
      rcases f.meet ha h₁ h₂ with h|h <;> constructor <;> linarith
    have h₃ := e.force hi e.miss.2.1 (fun h => by tauto)
    have ht := ha.equal.mpr hs.2
    rw [thin_equal h₃ f.ne hs.1,mem_insert,mem_singleton] at ht
    exact f.st (ht.resolve_left f.turn.ne).symm
  exact (e.toTriple.six he (e.first hj hj') ha h₁ h₂ hb hc).elim

private lemma Hole.impossible (e : Hole H q a b c u v) : False := by
  have hsub : edges H q ⊆ insert (v,u) ((across7 (trio a b c)).erase (u,a)) := by
    rintro ⟨i,j⟩ h
    have he := edge_mem.mp h
    by_cases hi : i ∈ trio a b c
    · have hj : j ∉ trio a b c := fun h => e.toTriple.internal hi h he
      have hb := (thin_mem.mp (e.left hj)).1
      exact (e.toTriple.internal hi (by simp [trio] : b ∈ trio a b c) (e.toFull.chain he hb).1).elim
    by_cases hj : j ∈ trio a b c
    · have hn : (i,j) ≠ (u,a) := fun hh => e.miss.2.2 (by
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
        exact he)
      exact mem_insert_of_mem (mem_erase.mpr ⟨hn,mem_product.mpr ⟨mem_compl.mpr hi,hj⟩⟩)
    obtain ⟨rfl,rfl⟩ := e.unique hi hj he
    exact mem_insert_self _ _
  have hu : (u,a) ∈ across7 (trio a b c) := (mem_sdiff.mp e.miss.mem).1
  have hh := (e.many.trans (card_le_card hsub)).trans (card_insert_le _ _)
  rw [card_erase_of_mem hu,across7,card_product,card_compl,ZMod.card,trio,
    card_eq_three.mpr ⟨a,b,c,e.ab,e.ac,e.bc,rfl⟩] at hh
  contradiction

private lemma Triple.impossible (e : Triple H q a b c) : False := by
  have hs (a b c u) (f : Triple H q a b c) (h : Skip H q (trio a b c) u a) : False := by
    obtain ⟨_,_,_,_,_,g⟩ := f.find_hole h
    exact g.impossible
  apply e.no_complete
  rintro ⟨i,j⟩ h
  obtain ⟨hi,hj⟩ := mem_product.mp h
  have hu : i ∉ trio a b c := mem_compl.mp hi
  rw [edge_mem]
  by_contra hn
  simp only [trio,mem_insert,mem_singleton] at hj
  rcases hj with rfl|rfl|rfl
  · exact hs _ _ _ _ e ⟨hu,by simp [trio],hn⟩
  · exact hs _ _ _ _ e.swap ⟨by rwa [trio_swap],by simp [trio],hn⟩
  exact hs _ _ _ _ e.flip.swap ⟨by rwa [trio_swap,trio_flip],by simp [trio],hn⟩



private lemma Dense.no_trio (e : Dense H q) (hn : ∀ x, ¬Anchor H q x)
    (hc : F.card = 3) (h : across7 F ⊆ edges H q ∨ (across7 F \ thin H q).card ≤ 2) :
    False := by
  obtain ⟨a,b,c,ab,ac,bc,he⟩ := card_eq_three.mp hc
  rw [he] at h
  exact Triple.impossible (a:=a) (b:=b) (c:=c) ⟨e,ab,ac,bc,hn,h⟩

private lemma edge_inv : Edge (invertEntries H) q i j ↔ Edge H q j i := by
  simp only [Edge,floor_neg,ne_comm]

private lemma thin_inv : (i,j) ∈ thin (invertEntries H) q ↔ (j,i) ∈ thin H q := by
  rw [thin_mem,thin_mem,edge_inv,floor_neg]

private lemma card_thin_inv (H : Matrix (ZMod 7) (ZMod 7) ℂ) (q) :
    (thin (invertEntries H) q).card = (thin H q).card := by
  have he : thin (invertEntries H) q = (thin H q).image Prod.swap := by
    ext ⟨i,j⟩
    rw [thin_inv]
    simp [mem_image,Prod.exists]
  rw [he,card_image_of_injective _ Prod.swap_injective]

private lemma Full.cross_two (e : Full H) (hn : ∀ x, ¬Anchor H q x)
    (hc : F.card = 2) (h : across7 F ⊆ edges H q) : False := by
  obtain ⟨i,j,ij,hf⟩ := card_eq_two.mp hc
  have hi : i ∈ F := by rw [hf]; simp
  have hj : j ∈ F := by rw [hf]; simp
  have aux (x) (hx : x ∈ F) (y) (hy : y ∉ F) : Edge H q y x :=
    edge_mem.mp (h (mem_product.mpr ⟨mem_compl.mpr hy,hx⟩))
  have hi' : ¬Edge H q j i := fun he => hn i (fun x hx => by
    by_cases h : x ∈ F
    · simp [hf,hx] at h
      rw [h]; exact he
    exact aux _ hi _ h)
  rw [edge_iff,and_iff_right ij.symm] at hi'
  push Not at hi'
  obtain ⟨s,hs⟩ := hi'
  obtain ⟨x,hx,he⟩ := e.repeat_down q j s
  have hh : x ∉ F := by
    rw [hf]
    simp [hx,show x ≠ i from fun h => hs.not_ge (h ▸ he)]
  exact hs.not_ge (((aux _ hi x hh).le _).trans he)

private lemma Dense.no_ten (e : Dense H q) (hn : ∀ x, ¬Anchor H q x)
    (hc : F.card ≤ 3) (hs : thin H q ⊆ across7 F) (ht : 10 ≤ (thin H q).card) : False := by
  have hh := ht.trans (card_le_card hs)
  rw [across7,card_product,card_compl,ZMod.card] at hh
  rcases (show F.card = 2 ∨ F.card = 3 by
    generalize F.card = n at *
    interval_cases n <;> first | contradiction | decide) with he|he
  · apply e.toFull.cross_two hn he
    have hw : thin H q = across7 F := eq_of_subset_of_card_le hs (by
      rw [across7,card_product,card_compl,ZMod.card,he]
      exact ht)
    rw [← hw]; exact thin_sub _ _
  apply e.no_trio hn he
  right
  rw [card_sdiff_of_subset hs,across7,card_product,card_compl,ZMod.card,he]
  omega

private lemma Dense.fourteen (e : Dense H q) (hn : ∀ x, ¬Anchor H q x)
    (hm : ∀ x, ¬Anchor (invertEntries H) q x) : 14 ≤ (edges H q).card := by
  by_contra! h
  have hh := e.bound
  have ht : 10 ≤ (thin H q).card := by omega
  have hs : thin H q ⊆ across7 (src H q)ᶜ := by
    rw [across7,compl_compl]
    rintro ⟨i,j⟩ he
    exact mem_product.mpr ⟨src_mem.mpr ⟨j,he⟩,mem_compl.mpr (e.toFull.target he)⟩
  by_cases hc : (src H q).card ≤ 3
  · apply e.inv.no_ten hm hc _ (by rwa [card_thin_inv])
    rintro ⟨i,j⟩ he
    have he := thin_inv.mp he
    exact mem_product.mpr ⟨mem_compl.mpr (e.toFull.target he),src_mem.mpr ⟨i,he⟩⟩
  exact e.no_ten hn (by rw [card_compl,ZMod.card]; omega) hs ht



private noncomputable def holes (H : Matrix (ZMod 7) (ZMod 7) ℂ) (q : ZMod 7) :=
  (univ : Finset (ZMod 7)).powersetCard 2 \
    (edges H q).image (fun p => ({p.1,p.2} : Finset _))

private lemma pair_iff {i j x y : ZMod 7} (hi : i ≠ j) :
    ({i,j} : Finset _) = {x,y} ↔ (i = x ∧ j = y) ∨ (i = y ∧ j = x) := by
  constructor
  · intro h
    have h₁ : i ∈ ({x,y} : Finset _) := by rw [← h]; simp
    have h₂ : j ∈ ({x,y} : Finset _) := by rw [← h]; simp
    simp only [mem_insert,mem_singleton] at h₁ h₂
    grind only
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · rfl
  exact pair_comm _ _

private lemma hole_mem : ({i,j} : Finset _) ∈ holes H q ↔
    i ≠ j ∧ ¬Edge H q i j ∧ ¬Edge H q j i := by
  rw [holes,mem_sdiff,mem_powersetCard]
  by_cases hn : i = j
  · simp [hn]
  simp only [subset_univ,card_pair hn,true_and,hn,ne_eq,not_false_eq_true]
  simp only [mem_image,Prod.exists,edge_mem]
  constructor
  · intro h
    exact ⟨fun he => h ⟨i,j,he,rfl⟩,fun he => h ⟨j,i,he,pair_comm _ _⟩⟩
  rintro ⟨hi,hj⟩ ⟨x,y,he,hh⟩
  rcases (pair_iff hn).mp hh.symm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hi he
  exact hj he

private lemma Full.nholes (e : Full H) (q) : (holes H q).card = 21 - (edges H q).card := by
  let f := fun p : ZMod 7 × ZMod 7 => ({p.1,p.2} : Finset _)
  have hs : (edges H q).image f ⊆ (univ : Finset (ZMod 7)).powersetCard 2 := by
    intro p hp
    obtain ⟨⟨i,j⟩,h,rfl⟩ := mem_image.mp hp
    exact mem_powersetCard.mpr ⟨subset_univ _,card_pair (edge_mem.mp h).1⟩
  have he : Set.InjOn f ↑(edges H q) := by
    rintro ⟨i,j⟩ hi ⟨x,y⟩ hx hh
    have hv := edge_mem.mp hi
    rcases (pair_iff hv.1).mp hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    exact (e.asym hv (edge_mem.mp hx)).elim
  rw [holes,card_sdiff_of_subset hs,card_image_of_injOn he,card_powersetCard,card_univ,ZMod.card]
  rfl

private lemma holes_inv (H : Matrix (ZMod 7) (ZMod 7) ℂ) (q) :
    holes (invertEntries H) q = holes H q := by
  rw [holes,assert_swap,image_image,holes]
  congr 1
  apply image_congr
  intro x _
  exact pair_comm _ _

private lemma hole_pair {E : Finset (ZMod 7)} (h : E ∈ holes H q) : E.card = 2 :=
  (mem_powersetCard.mp (mem_sdiff.mp h).1).2

private structure OpenEnds (H : Matrix (ZMod 7) (ZMod 7) ℂ) (q : ZMod 7) : Prop
    extends Dense H q where
  lo : ∀ i, ¬Anchor H q i
  hi : ∀ i, ¬Anchor (invertEntries H) q i

private lemma OpenEnds.inv (e : OpenEnds H q) : OpenEnds (invertEntries H) q := by
  refine ⟨e.toDense.inv,e.hi,?_⟩
  have he : invertEntries (invertEntries H) = H := by ext; simp [invertEntries]
  rw [he]
  exact e.lo

private lemma OpenEnds.few (e : OpenEnds H q) : (holes H q).card ≤ 7 := by
  rw [e.toFull.nholes]
  have := e.toDense.fourteen e.lo e.hi
  omega

private lemma OpenEnds.no_cut (e : OpenEnds H q) (h : F.Nonempty) (hc : F.card ≤ 3)
    (he : across7 F ⊆ edges H q) : False := by
  have hh := card_pos.mpr h
  rcases (show F.card = 1 ∨ F.card = 2 ∨ F.card = 3 by omega) with h₁|h₂|h₃
  · obtain ⟨x,hx⟩ := card_eq_one.mp h₁
    exact e.lo x (fun y hy => edge_mem.mp (he (mem_product.mpr
      ⟨mem_compl.mpr (by simpa [hx] using hy),by simp [hx]⟩)))
  · exact e.toFull.cross_two e.lo h₂ he
  exact e.toDense.no_trio e.lo h₃ (.inl he)

private noncomputable def lower (H : Matrix (ZMod 7) (ZMod 7) ℂ) (q i : ZMod 7) :=
  open Classical in univ.filter (fun j => Edge H q i j)

private lemma lower_mem : j ∈ lower H q i ↔ Edge H q i j := by simp [lower]

private lemma OpenEnds.under (e : OpenEnds H q)
    (h : ∀ j, ({i,j} : Finset _) ∉ holes H q) : 4 ≤ (lower H q i).card := by
  by_contra! hc
  have h₁ : (lower H q i).Nonempty := by
    have hn := e.lo i
    unfold Anchor at hn
    push Not at hn
    obtain ⟨j,hj,he⟩ := hn
    exact ⟨j,lower_mem.mpr (Classical.byContradiction fun hh => h j (hole_mem.mpr
      ⟨hj.symm,hh,he⟩))⟩
  apply e.no_cut h₁ (Nat.le_of_lt_succ hc)
  rintro ⟨x,y⟩ hv
  obtain ⟨hx,hy⟩ := mem_product.mp hv
  have hy := lower_mem.mp hy
  rw [edge_mem]
  by_cases he : x = i
  · rw [he]; exact hy
  have hi : Edge H q x i := Classical.byContradiction fun hn => h x (hole_mem.mpr
    ⟨Ne.symm he,fun hh => mem_compl.mp hx (lower_mem.mpr hh),hn⟩)
  exact (e.toFull.chain hi hy).1

private lemma OpenEnds.incident (e : OpenEnds H q) (i) :
    ∃ j, ({i,j} : Finset _) ∈ holes H q := by
  by_contra! h
  have h₁ := e.under h
  have h₂ := e.inv.under (i:=i) (by rwa [holes_inv])
  have hd : Disjoint (lower H q i) (lower (invertEntries H) q i) := by
    refine disjoint_left.mpr fun j hj hk => ?_
    exact e.toFull.asym (lower_mem.mp hj) (edge_inv.mp (lower_mem.mp hk))
  have hh := card_le_univ (lower H q i ∪ lower (invertEntries H) q i)
  rw [card_union_of_disjoint hd,ZMod.card] at hh
  omega



private def Down (H : Matrix (ZMod 7) (ZMod 7) ℂ) (q i j : ZMod 7) := i = j ∨ Edge H q i j

private def Least (H : Matrix (ZMod 7) (ZMod 7) ℂ) (q i : ZMod 7) := ∀ j, ¬Edge H q i j

private noncomputable def roots7 (H : Matrix (ZMod 7) (ZMod 7) ℂ) (q : ZMod 7) :=
  open Classical in univ.filter (Least H q)

private lemma root_mem : i ∈ roots7 H q ↔ Least H q i := by simp [roots7]

private lemma Down.trans (e : Full H) (h : Down H q i j) (h' : Down H q j k) : Down H q i k := by
  rcases h with rfl|h
  · exact h'
  rcases h' with rfl|h'
  · exact .inr h
  exact .inr (e.chain h h').1

private lemma Down.le (h : Down H q i j) (s) : V H q j s ≤ V H q i s := by
  rcases h with rfl|h
  · exact le_rfl
  exact h.le _

private lemma Full.descend (e : Full H) (q i) :
    ∃ j ∈ roots7 H q, Down H q i j := by
  classical
  let F := univ.filter fun x => Down H q i x
  have hi : i ∈ F := mem_filter.mpr ⟨mem_univ _,.inl rfl⟩
  obtain ⟨j,hj,hh⟩ := exists_min_image F (fun j => (lower H q j).card) ⟨i,hi⟩
  have h := (mem_filter.mp hj).2
  refine ⟨j,root_mem.mpr ?_,h⟩
  intro k he
  have hk := hh k (mem_filter.mpr ⟨mem_univ _,h.trans e (.inr he)⟩)
  have hsub : lower H q k ⊂ lower H q j := by
    refine ⟨fun u hu => lower_mem.mpr (e.chain he (lower_mem.mp hu)).1,?_⟩
    exact fun hn => (lower_mem.mp (hn (lower_mem.mpr he))).1 rfl
  exact hk.not_gt (card_lt_card hsub)

private lemma OpenEnds.roots (e : OpenEnds H q) : 2 ≤ (roots7 H q).card := by
  obtain ⟨i,hi,-⟩ := e.toFull.descend q 0
  apply one_lt_card.mpr
  by_contra! h
  apply e.lo i
  intro j hj
  obtain ⟨k,hk,hv⟩ := e.toFull.descend q j
  have hh := h i hi k hk
  have he : i = k := hh
  rw [he] at hj ⊢
  exact Or.resolve_left hv hj

private lemma OpenEnds.partner (e : OpenEnds H q) (he : roots7 H q = {i,j}) (hij : i ≠ j) :
    ∃ u, Edge H q u i ∧ ¬Edge H q u j ∧ u ≠ j := by
  have hi := root_mem.mp (show i ∈ roots7 H q by rw [he]; simp)
  have hh : ∃ s, V H q i s < V H q j s := by
    by_contra! hn
    exact hi j (edge_iff.mpr ⟨hij,hn⟩)
  obtain ⟨s,hs⟩ := hh
  obtain ⟨u,hu,he'⟩ := e.toFull.repeat_down q i s
  have hn : ¬Down H q u j := fun h => hs.not_ge ((h.le s).trans he')
  obtain ⟨r,hr,h⟩ := e.toFull.descend q u
  simp only [he,mem_insert,mem_singleton] at hr
  rcases hr with rfl|rfl
  · exact ⟨u,Or.resolve_left h hu,fun h => hn (.inr h),fun h => hn (.inl h)⟩
  exact (hn h).elim

private def Apart (H : Matrix (ZMod 7) (ZMod 7) ℂ) (q i j : ZMod 7) :=
  ∀ x, Down H q i x → Down H q j x → False

private lemma Apart.hole (h : Apart H q i j) : ({i,j} : Finset _) ∈ holes H q :=
  hole_mem.mpr ⟨fun h' => h j (.inl h') (.inl rfl),fun h' => h j (.inr h') (.inl rfl),
    fun h' => h i (.inl rfl) (.inr h')⟩

private lemma roots_apart (hi : Least H q i) (hj : Least H q j) (hn : i ≠ j) :
    Apart H q i j := by
  intro x hx hy
  exact hn ((Or.resolve_right hx (hi x)).trans (Or.resolve_right hy (hj x)).symm)

private lemma square_apart (e : Full H) (he : roots7 H q = {i,j})
    (hu : ¬Down H q u j) (hv : ¬Down H q v i) : Apart H q u v := by
  intro x ha hb
  obtain ⟨t,ht,hh⟩ := e.descend q x
  simp only [he,mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl
  · exact hv (hb.trans e hh)
  exact hu (ha.trans e hh)

private abbrev LinkSet := Finset (Finset (ZMod 7))
private def nodes (C : LinkSet) := C.biUnion id

private structure Cycle (H : Matrix (ZMod 7) (ZMod 7) ℂ) (q : ZMod 7) (C : LinkSet) : Prop where
  sub : C ⊆ holes H q
  sep : ∀ i j, ({i,j} : Finset _) ∈ C → Apart H q i j
  size : C.card = 3 ∨ C.card = 4
  card : (nodes C).card = C.card
  small : C.card = 3 → ∀ i ∈ nodes C, Least H q i
  avoid : ∀ i, ∃ E ∈ C, i ∉ E
  keep : ∀ E ∈ C, nodes (C.erase E) = nodes C

variable {C L : LinkSet}

private lemma nodes_mem : i ∈ nodes C ↔ ∃ E ∈ C, i ∈ E := mem_biUnion

private lemma node_sub (h : F ∈ C) : F ⊆ nodes C :=
  fun _ hi => nodes_mem.mpr ⟨F,h,hi⟩

private lemma nodes_mono (h : C ⊆ L) : nodes C ⊆ nodes L := by
  intro x hx
  obtain ⟨E,hE,ht⟩ := nodes_mem.mp hx
  exact node_sub (h hE) ht

private lemma Cycle.strict (e : Cycle H q C) (h : L ⊂ C) (hl : L.Nonempty) :
    L.card < (nodes L).card := by
  obtain ⟨E,hE⟩ := hl
  have hh := card_lt_card h
  have hv := e.size
  have h₁ := card_le_card (node_sub hE)
  rw [hole_pair (e.sub (h.1 hE))] at h₁
  by_cases he : L.card ≤ 1
  · omega
  by_cases he' : L.card = 2
  · obtain ⟨U,V,hne,hL⟩ := card_eq_two.mp he'
    have hu : U ∈ L := by rw [hL]; simp
    have hv : V ∈ L := by rw [hL]; simp
    by_contra! hn
    apply hne
    have aux (T) (ht : T ∈ L) : T = nodes L := eq_of_subset_of_card_le (node_sub ht)
      (hn.trans_eq (he'.trans (hole_pair (e.sub (h.1 ht))).symm))
    exact (aux U hu).trans (aux V hv).symm
  obtain ⟨T,hT⟩ := card_eq_one.mp (show (C \ L).card = 1 by
    rw [card_sdiff_of_subset h.1]; omega)
  obtain ⟨hc,ht⟩ := mem_sdiff.mp (show T ∈ C \ L by rw [hT]; simp)
  have hm : L = C.erase T := eq_of_subset_of_card_le
    (fun x hx => mem_erase.mpr ⟨by rintro rfl; contradiction,h.1 hx⟩)
    (by rw [card_erase_of_mem hc]; omega)
  rw [hm,e.keep _ hc,e.card,card_erase_of_mem hc]
  omega



private lemma Apart.symm (e : Apart H q a b) : Apart H q b a := fun x h h' => e x h' h

private lemma cycle_keep (h : ∀ i ∈ nodes C, ∃ E ∈ C, ∃ F ∈ C, E ≠ F ∧ i ∈ E ∧ i ∈ F)
    (E) (_ : E ∈ C) : nodes (C.erase E) = nodes C := by
  apply Subset.antisymm (nodes_mono (erase_subset _ _))
  intro i hi
  obtain ⟨U,hu,V,hv,hn,hi,hj⟩ := h i hi
  by_cases he : U = E
  · exact node_sub (mem_erase.mpr ⟨fun h => hn (he.trans h.symm),hv⟩) hj
  exact node_sub (mem_erase.mpr ⟨he,hu⟩) hi

private lemma apart_pair (e : Apart H q a b) (h : ({x,y} : Finset _) = {a,b}) : Apart H q x y := by
  rcases (pair_iff (hole_mem.mp e.hole).1).mp h.symm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact e
  exact e.symm

private lemma triangle_cycle (ha : Least H q a) (hb : Least H q b) (hc : Least H q c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : ∃ C, Cycle H q C := by
  let E : Finset (ZMod 7) := {a,b}
  let F : Finset (ZMod 7) := {a,c}
  let G : Finset (ZMod 7) := {b,c}
  let C : LinkSet := {E,F,G}
  have ef : E ≠ F := by simp [E,F,Ne,pair_iff ab,bc,ac]
  have eg : E ≠ G := by simp [E,G,Ne,pair_iff ab,ac,ab]
  have fg : F ≠ G := by simp [F,G,Ne,pair_iff ac,ac,ab]
  have h₁ := roots_apart ha hb ab
  have h₂ := roots_apart ha hc ac
  have h₃ := roots_apart hb hc bc
  have hn : nodes C = {a,b,c} := by
    ext x
    simp [nodes,C,E,F,G]
  have hs : C.card = 3 := card_eq_three.mpr ⟨E,F,G,ef,eg,fg,rfl⟩
  have hm : E ∈ C ∧ F ∈ C ∧ G ∈ C := by simp [C]
  refine ⟨C,?_,?_,.inl hs,by rw [hs,hn,card_eq_three.mpr ⟨a,b,c,ab,ac,bc,rfl⟩],?_,?_,cycle_keep ?_⟩
  · simp only [C,insert_subset_iff,singleton_subset_iff]
    exact ⟨h₁.hole,h₂.hole,h₃.hole⟩
  · intro x y h
    simp only [C,mem_insert,mem_singleton] at h
    rcases h with h|h|h
    · exact apart_pair h₁ h
    · exact apart_pair h₂ h
    exact apart_pair h₃ h
  · intro _ x hx
    simp only [hn,mem_insert,mem_singleton] at hx
    grind only
  · intro x
    by_cases hx : x = a
    · exact ⟨G,hm.2.2,by simp [G,hx,ab,ac]⟩
    by_cases hy : x = b
    · exact ⟨F,hm.2.1,by simp [F,hy,ab.symm,bc]⟩
    exact ⟨E,hm.1,by simp [E,hx,hy]⟩
  intro x hx
  simp only [hn,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl
  · exact ⟨E,hm.1,F,hm.2.1,ef,by simp [E],by simp [F]⟩
  · exact ⟨E,hm.1,G,hm.2.2,eg,by simp [E],by simp [G]⟩
  exact ⟨F,hm.2.1,G,hm.2.2,fg,by simp [F],by simp [G]⟩

private lemma square_cycle (ha : Apart H q a b) (hb : Apart H q a d)
    (hc : Apart H q c b) (hd : Apart H q c d) (ac : a ≠ c) (bd : b ≠ d) :
    ∃ C, Cycle H q C := by
  have ab := (hole_mem.mp ha.hole).1
  have ad := (hole_mem.mp hb.hole).1
  have cb := (hole_mem.mp hc.hole).1
  have cd := (hole_mem.mp hd.hole).1
  let E : Finset (ZMod 7) := {a,b}
  let F : Finset (ZMod 7) := {a,d}
  let G : Finset (ZMod 7) := {c,b}
  let K : Finset (ZMod 7) := {c,d}
  let C : LinkSet := {E,F,G,K}
  have ef : E ≠ F := by simp [E,F,Ne,pair_iff ab,bd,ad]
  have eg : E ≠ G := by simp [E,G,Ne,pair_iff ab,ac,ab]
  have ek : E ≠ K := by simp [E,K,Ne,pair_iff ab,ac,ad]
  have fg : F ≠ G := by simp [F,G,Ne,pair_iff ad,ac,ab]
  have fk : F ≠ K := by simp [F,K,Ne,pair_iff ad,ac,ad]
  have gk : G ≠ K := by simp [G,K,Ne,pair_iff cb,bd,cd]
  have hn : nodes C = {a,b,c,d} := by
    ext x
    simp [nodes,C,E,F,G,K]
    tauto
  have hs : C.card = 4 := card_eq_four.mpr ⟨E,F,G,K,ef,eg,ek,fg,fk,gk,rfl⟩
  obtain ⟨hE,hF,hG,hK⟩ : E ∈ C ∧ F ∈ C ∧ G ∈ C ∧ K ∈ C := by simp [C]
  refine ⟨C,?_,?_,.inr hs,by rw [hs,hn,card_eq_four.mpr ⟨a,b,c,d,ab,ac,ad,cb.symm,bd,cd,rfl⟩],
    by omega,?_,cycle_keep ?_⟩
  · simp only [C,insert_subset_iff,singleton_subset_iff]
    exact ⟨ha.hole,hb.hole,hc.hole,hd.hole⟩
  · intro x y h
    simp only [C,mem_insert,mem_singleton] at h
    rcases h with h|h|h|h
    · exact apart_pair ha h
    · exact apart_pair hb h
    · exact apart_pair hc h
    exact apart_pair hd h
  · intro x
    by_cases hx : x = a ∨ x = b
    · exact ⟨K,hK,by simp only [K,mem_insert,mem_singleton]; grind only⟩
    exact ⟨E,hE,by simpa only [E,mem_insert,mem_singleton] using hx⟩
  intro x hx
  simp only [hn,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact ⟨E,hE,F,hF,ef,by simp [E],by simp [F]⟩
  · exact ⟨E,hE,G,hG,eg,by simp [E],by simp [G]⟩
  · exact ⟨G,hG,K,hK,gk,by simp [G],by simp [K]⟩
  exact ⟨F,hF,K,hK,fk,by simp [F],by simp [K]⟩

private lemma OpenEnds.cycle (e : OpenEnds H q) : ∃ C, Cycle H q C := by
  rcases e.roots.eq_or_lt with h|h
  · obtain ⟨i,j,ij,he⟩ := card_eq_two.mp h.symm
    obtain ⟨u,hu,hu',hu''⟩ := e.partner he ij
    obtain ⟨v,hv,hv',hv''⟩ := e.partner (he.trans (pair_comm _ _)) ij.symm
    have hi := root_mem.mp (show i ∈ roots7 H q by rw [he]; simp)
    have hj := root_mem.mp (show j ∈ roots7 H q by rw [he]; simp)
    have h₁ : ¬ Down H q i j := fun h => h.elim ij (hi j)
    have h₂ : ¬ Down H q j i := fun h => h.elim ij.symm (hj i)
    have h₃ : ¬ Down H q u j := fun h => h.elim hu'' hu'
    have h₄ : ¬ Down H q v i := fun h => h.elim hv'' hv'
    exact square_cycle (roots_apart hi hj ij) (square_apart e.toFull he h₁ h₄)
      (square_apart e.toFull he h₃ h₂) (square_apart e.toFull he h₃ h₄) hu.1.symm hv.1.symm
  obtain ⟨S,hS,hc⟩ := exists_subset_card_eq (show 3 ≤ (roots7 H q).card from h)
  obtain ⟨a,b,c,ab,ac,bc,hs⟩ := card_eq_three.mp hc
  rw [hs] at hS
  simp only [insert_subset_iff,singleton_subset_iff] at hS
  exact triangle_cycle (root_mem.mp hS.1) (root_mem.mp hS.2.1)
    (root_mem.mp hS.2.2) ab ac bc



private lemma node_pair (h : ({i,j} : Finset _) ∈ C) : i ∈ nodes C ∧ j ∈ nodes C :=
  ⟨node_sub h (by simp),node_sub h (by simp)⟩

private lemma nodes_union (C L : LinkSet) : nodes (C ∪ L) = nodes C ∪ nodes L := by
  ext x
  simp only [nodes_mem,mem_union]
  grind only

private lemma OpenEnds.shared (e : OpenEnds H q) (c : Cycle H q C)
    (g : Cycle (invertEntries H) q L) (h : F ∈ C ∩ L) (hx : x ∉ F) :
    ∃ y ∈ F, ({x,y} : Finset _) ∈ holes H q := by
  obtain ⟨hc,hg⟩ := mem_inter.mp h
  obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp (hole_pair (c.sub hc))
  by_contra! hn
  have cmp (y) (hy : y ∈ ({i,j} : Finset _)) : Edge H q x y ∨ Edge H q y x := by
    by_contra! hh
    exact hn y hy (hole_mem.mpr ⟨fun h => hx (h.symm ▸ hy),hh.1,hh.2⟩)
  have h₁ := c.sep _ _ hc
  have h₂ := g.sep _ _ hg
  rcases cmp i (by simp) with hi|hi <;> rcases cmp j (by simp) with hj|hj
  · exact h₂ x (.inr (edge_inv.mpr hi)) (.inr (edge_inv.mpr hj))
  · exact h₁ i (.inl rfl) (.inr (e.toFull.chain hj hi).1)
  · exact h₁ j (.inr (e.toFull.chain hi hj).1) (.inl rfl)
  exact h₁ x (.inr hi) (.inr hj)

private lemma cycle_card (c : Cycle H q C) {K : LinkSet} (hs : K ⊆ C) (hk : K.Nonempty) :
    K.card ≤ (nodes K).card ∧ (K.card = (nodes K).card → K = C) := by
  rcases hs.eq_or_ssubset with rfl|h
  · exact ⟨c.card.ge,fun _ => rfl⟩
  exact ⟨(c.strict h hk).le,fun hh => ((c.strict h hk).ne hh).elim⟩

private lemma OpenEnds.disjoint (e : OpenEnds H q) (c : Cycle H q C)
    (g : Cycle (invertEntries H) q L) : Disjoint C L := by
  classical
  by_contra hn
  obtain ⟨F,hc,hg⟩ := not_disjoint_iff.mp hn
  have hF : F ∈ C ∩ L := mem_inter.mpr ⟨hc,hg⟩
  let S := nodes (C ∪ L)
  have hsub : C ∪ L ⊆ holes H q := union_subset c.sub (by rw [← holes_inv H]; exact g.sub)
  have h₁ := card_le_card (show nodes (C ∩ L) ⊆ nodes C ∩ nodes L from
    subset_inter (nodes_mono inter_subset_left) (nodes_mono inter_subset_right))
  have h₂ := card_union_add_card_inter (nodes C) (nodes L)
  rw [← nodes_union,c.card,g.card] at h₂
  have h₃ := card_union_add_card_inter C L
  obtain ⟨h₄,ht₁⟩ := cycle_card c inter_subset_left ⟨F,hF⟩
  obtain ⟨-,ht₂⟩ := cycle_card g inter_subset_right ⟨F,hF⟩
  have hh (x) (hx : x ∈ Sᶜ) : ∃ y, y ∈ F ∧ ({x,y} : Finset _) ∈ holes H q :=
    e.shared c g hF (fun h => mem_compl.mp hx (node_sub (mem_union_left L hc) h))
  choose! y hy hy' using hh
  let P : ZMod 7 → Finset (ZMod 7) := fun x => {x,y x}
  have hyS (x) (hx : x ∈ Sᶜ) : y x ∈ S := node_sub (mem_union_left L hc) (hy x hx)
  have hp : Sᶜ.image P ⊆ holes H q \ (C ∪ L) := by
    intro V hV
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hV
    exact mem_sdiff.mpr ⟨hy' _ hx,fun hm => mem_compl.mp hx (node_pair hm).1⟩
  have hj : Set.InjOn P ↑Sᶜ := by
    intro x hx z hz h
    have ha : x ∈ P z := h ▸ (show x ∈ P x by simp [P])
    exact (mem_insert.mp ha).resolve_right fun h' =>
      mem_compl.mp hx ((mem_singleton.mp h').symm ▸ hyS z hz)
  have hn₁ := card_le_card hp
  rw [card_image_of_injOn hj,card_compl,ZMod.card,card_sdiff_of_subset hsub] at hn₁
  have hn₂ := card_le_univ S
  rw [ZMod.card] at hn₂
  have hn₃ := card_le_card hsub
  have hn₄ := e.few
  change S.card + _ = _ at h₂
  have he : (C ∩ L).card = (nodes (C ∩ L)).card := by omega
  have hcl : C = L := (ht₁ he).symm.trans (ht₂ he)
  have heq : Sᶜ.image P = holes H q \ (C ∪ L) := by
    refine eq_of_subset_of_card_le hp ?_
    rw [card_image_of_injOn hj,card_compl,ZMod.card,card_sdiff_of_subset hsub]
    omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < Sᶜ.card by
    rw [card_compl,ZMod.card]
    have hsz : S.card = C.card := by simp only [S,← hcl,union_self,c.card]
    have := c.size
    omega)
  obtain ⟨G,hG,hnot⟩ := c.avoid (y x)
  obtain ⟨z,hz,hh⟩ := e.shared (x:=x) c g (mem_inter.mpr ⟨hG,hcl ▸ hG⟩)
    (fun h => mem_compl.mp hx (node_sub (mem_union_left L hG) h))
  have hl : ({x,z} : Finset _) ∈ Sᶜ.image P :=
    heq.symm ▸ mem_sdiff.mpr ⟨hh,fun h => mem_compl.mp hx (node_pair h).1⟩
  obtain ⟨u,hu,he⟩ := mem_image.mp hl
  have hx' : x ∈ P u := by rw [he]; simp
  have hux : x = u := (mem_insert.mp hx').resolve_right
    (fun h => mem_compl.mp hx ((mem_singleton.mp h).symm ▸ hyS _ hu))
  subst u
  have hz' : z ∈ P x := by rw [he]; simp
  have hzx : z ≠ x := (hole_mem.mp hh).1.symm
  exact hnot ((mem_singleton.mp ((mem_insert.mp hz').resolve_left hzx)) ▸ hz)



private lemma OpenEnds.hit (e : OpenEnds H q) (c : Cycle H q C) (hc : C.card = 3) :
    ∃ i ∈ nodes C, ∃ j ∉ nodes C, ({i,j} : Finset _) ∈ holes H q := by
  by_contra! hn
  apply e.toDense.no_trio e.lo (c.card.trans hc)
  left
  rintro ⟨j,i⟩ h
  obtain ⟨hj,hi⟩ := mem_product.mp h
  have h₁ := hn i hi j (mem_compl.mp hj)
  rw [edge_mem]
  exact Classical.byContradiction fun h => h₁ (hole_mem.mpr
    ⟨fun he => mem_compl.mp hj (he ▸ hi),c.small hc i hi j,h⟩)

private lemma OpenEnds.isolate (e : OpenEnds H q) (hi : Least H q i)
    (hi' : Least (invertEntries H) q i) : ((holes H q).filter fun E => i ∉ E).card ≤ 1 := by
  have aux : 6 ≤ ((holes H q).filter fun E => i ∈ E).card := by
    have h := card_le_card_of_injOn (s:=univ.erase i)
      (t:=(holes H q).filter fun E => i ∈ E) (fun x => ({i,x} : Finset _))
    have hh : (univ.erase i).card = 6 := by rw [card_erase_of_mem (mem_univ i),card_univ,ZMod.card]
    rw [← hh]
    apply h
    · intro x hx
      have hx := (mem_erase.mp hx).1
      exact mem_filter.mpr ⟨hole_mem.mpr ⟨hx.symm,hi _,fun he => hi' _ (edge_inv.mpr he)⟩,by simp⟩
    intro x hx y hy he
    rcases (pair_iff (mem_erase.mp hx).1.symm).mp he with h|h
    · exact h.2
    exact ((mem_erase.mp hx).1 h.2).elim
  have hh := card_filter_add_card_filter_not (s:=holes H q) (fun E => i ∈ E)
  have := e.few
  omega

private lemma OpenEnds.vertices (e : OpenEnds H q) (c : Cycle H q C)
    (g : Cycle (invertEntries H) q L) : Disjoint (nodes C) (nodes L) := by
  have hd := e.disjoint c g
  have hsub : C ∪ L ⊆ holes H q := union_subset c.sub (by rw [← holes_inv H]; exact g.sub)
  have hh := (card_le_card hsub).trans e.few
  rw [card_union_of_disjoint hd] at hh
  by_cases he : C.card + L.card = 7
  · have hs : C ∪ L = holes H q := eq_of_subset_of_card_le hsub (e.few.trans_eq
      (by rw [card_union_of_disjoint hd,he]))
    have hu : nodes C ∪ nodes L = univ := by
      rw [← nodes_union,hs]
      apply eq_univ_of_forall
      intro i
      obtain ⟨j,hj⟩ := e.incident i
      exact (node_pair hj).1
    have h := card_union_add_card_inter (nodes C) (nodes L)
    rw [hu,card_univ,ZMod.card,c.card,g.card,he] at h
    exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  have := c.size
  have := g.size
  apply disjoint_left.mpr
  intro x hx hy
  have hk := e.isolate (c.small (by omega) _ hx) (g.small (by omega) _ hy)
  obtain ⟨U,hU,hxU⟩ := c.avoid x
  obtain ⟨V,hV,hxV⟩ := g.avoid x
  have hv : V ∈ holes H q := hsub (mem_union_right C hV)
  have huv := card_le_one.mp hk U (mem_filter.mpr ⟨c.sub hU,hxU⟩)
    V (mem_filter.mpr ⟨hv,hxV⟩)
  exact disjoint_left.mp hd hU (huv.symm ▸ hV)

private lemma OpenEnds.impossible (e : OpenEnds H q) : False := by
  obtain ⟨C,c⟩ := e.cycle
  obtain ⟨L,g⟩ := e.inv.cycle
  have hd := e.disjoint c g
  have hv := e.vertices c g
  have hsub : C ∪ L ⊆ holes H q := union_subset c.sub (by rw [← holes_inv H]; exact g.sub)
  have h₁ : (holes H q \ (C ∪ L)).card + (C.card + L.card) ≤ 7 := by
    have hh := card_le_card hsub
    rw [card_sdiff_of_subset hsub,← card_union_of_disjoint hd,Nat.sub_add_cancel hh]
    exact e.few
  have nc (hc : C.card = 3) : ∃ x ∈ nodes C, ∃ y, ({x,y} : Finset _) ∈ holes H q \ (C ∪ L) := by
    obtain ⟨x,hx,y,hy,h⟩ := e.hit c hc
    refine ⟨x,hx,y,mem_sdiff.mpr ⟨h,fun hu => ?_⟩⟩
    exact (mem_union.mp hu).elim (fun h => hy (node_pair h).2)
      (fun h => disjoint_left.mp hv hx (node_pair h).1)
  have nl (hl : L.card = 3) : ∃ x ∈ nodes L, ∃ y, ({x,y} : Finset _) ∈ holes H q \ (C ∪ L) := by
    obtain ⟨x,hx,y,hy,h⟩ := e.inv.hit g hl
    rw [holes_inv] at h
    refine ⟨x,hx,y,mem_sdiff.mpr ⟨h,fun hu => ?_⟩⟩
    exact (mem_union.mp hu).elim (fun h => disjoint_left.mp hv (node_pair h).1 hx)
      (fun h => hy (node_pair h).2)
  have := c.size
  have := g.size
  have h₂ : 0 < (holes H q \ (C ∪ L)).card := by
    by_cases h : C.card = 3
    · obtain ⟨x,_,y,hy⟩ := nc h
      exact card_pos.mpr ⟨_,hy⟩
    obtain ⟨x,_,y,hy⟩ := nl (by omega)
    exact card_pos.mpr ⟨_,hy⟩
  obtain ⟨x,hx,y,hy⟩ := nc (by omega)
  obtain ⟨u,hu,v,hv'⟩ := nl (by omega)
  have h₃ := card_le_one.mp (show (holes H q \ (C ∪ L)).card ≤ 1 by omega)
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (nodes C ∪ nodes L)ᶜ.card by
    rw [card_compl,ZMod.card,card_union_of_disjoint hv,c.card,g.card]; omega)
  obtain ⟨w,hw⟩ := e.incident z
  have h₄ : ({z,w} : Finset _) ∈ holes H q \ (C ∪ L) :=
    mem_sdiff.mpr ⟨hw,fun h => mem_compl.mp hz (by rw [← nodes_union]; exact (node_pair h).1)⟩
  have h₅ : x ∈ ({z,w} : Finset _) := by rw [h₃ _ h₄ _ hy]; simp
  have h₆ : u ∈ ({z,w} : Finset _) := by rw [h₃ _ h₄ _ hv']; simp
  simp only [mem_insert,mem_singleton] at h₅ h₆
  have hxz : x ≠ z := fun h => mem_compl.mp hz (mem_union_left _ (h ▸ hx))
  have huz : u ≠ z := fun h => mem_compl.mp hz (mem_union_right _ (h ▸ hu))
  exact disjoint_left.mp hv hx (((h₅.resolve_left hxz).trans (h₆.resolve_left huz).symm).symm ▸ hu)

private lemma Dense.anchor (e : Dense H q) : (∃ i, Anchor H q i) ∨
    (∃ i, Anchor (invertEntries H) q i) := by
  by_contra! hn
  exact OpenEnds.impossible ⟨e,hn.1,hn.2⟩



private structure Corner (H : Matrix (ZMod 7) (ZMod 7) ℂ) (q z : ZMod 7) : Prop
    extends Dense H q where
  base : Anchor H q z

private lemma Full.corner (e : Full H) :
    ∃ M q z, Corner M q z := by
  obtain ⟨q,h⟩ := e.dense
  rcases h.anchor with ⟨z,hz⟩|⟨z,hz⟩
  · exact ⟨H,q,z,h,hz⟩
  exact ⟨invertEntries H,q,z,h.inv,hz⟩



/- The globally minimal row z and the anchor column q. `sites` records the positions, other than
q, where a row takes the same value as z. -/
private structure Origin (H : Matrix (ZMod 7) (ZMod 7) ℂ) (q z : ZMod 7) : Prop extends Full H where
  bot : Anchor H q z

private lemma Corner.origin (e : Corner H q z) : Origin H q z := ⟨e.toFull,e.base⟩

private def rest (q : ZMod 7) := (univ : Finset (ZMod 7)).erase q

private lemma rest_mem : s ∈ rest q ↔ s ≠ q := by simp [rest]
private lemma rest_size (q) : (rest q).card = 6 := by
  rw [rest,card_erase_of_mem (mem_univ q),card_univ,ZMod.card]

private noncomputable def sites (H : Matrix (ZMod 7) (ZMod 7) ℂ) (q z i : ZMod 7) :=
  (floorSet H i z).erase q

private noncomputable def T (H : Matrix (ZMod 7) (ZMod 7) ℂ) (q z i s : ZMod 7) :=
  code7 H z i s / code7 H z i q

private lemma T_nz (h : CHad H) (q z i s) : T H q z i s ≠ 0 :=
  div_ne_zero (cnz7 h _ _ _) (cnz7 h _ _ _)

private lemma T_trans (h : CHad H) (q z i s) : T Hᵀ z q s i = T H q z i s :=
  cross_codes h z i q s

private lemma Origin.low (e : Origin H q z) (i s) : V H q z s ≤ V H q i s := by
  by_cases hi : i = z
  · rw [hi]
  exact (e.bot _ hi).le _

private lemma Origin.transp (e : Origin H q z) : Origin Hᵀ z q := by
  refine ⟨e.toFull.transpose,fun i hi => edge_iff.mpr ⟨hi,fun s => ?_⟩⟩
  have h := e.low s i
  simp only [V,wt_transpose] at h ⊢
  linarith

private lemma Origin.at_q (e : Origin H q z) (i) : q ∈ floorSet H i z := by
  by_cases hi : i = z
  · simp [hi,floor_mem,gap]
  exact (e.bot _ hi).2

private lemma Origin.site (e : Origin H q z) :
    s ∈ sites H q z i ↔ s ≠ q ∧ V H q i s = V H q z s := by
  by_cases hi : i = z
  · simp [hi,sites,floor_mem,gap]
  rw [sites,mem_erase,(e.bot i hi).equal]

private lemma site_sub (H : Matrix (ZMod 7) (ZMod 7) ℂ) (q z i) : sites H q z i ⊆ rest q :=
  fun _ hs => rest_mem.mpr (mem_erase.mp hs).1

private lemma site_ne (hs : s ∈ sites H q z i) : s ≠ q := (mem_erase.mp hs).1

private lemma Origin.dual (e : Origin H q z) (hs : s ≠ q) (hi : i ≠ z) :
    i ∈ sites Hᵀ z q s ↔ s ∈ sites H q z i := by
  rw [e.transp.site,e.site,and_iff_right hi,and_iff_right hs]
  simp only [V,wt_transpose]
  constructor <;> intro h <;> linarith

private lemma Origin.insert_sites (e : Origin H q z) (i) :
    insert q (sites H q z i) = floorSet H i z := insert_erase (e.at_q i)

private lemma Origin.count (e : Origin H q z) (i) :
    (floorSet H i z).card = (sites H q z i).card + 1 := by
  rw [← e.insert_sites i,card_insert_of_notMem (show q ∉ sites H q z i from notMem_erase _ _)]

private lemma Origin.nonempty (e : Origin H q z) (i) : (sites H q z i).Nonempty := by
  have h := floor_bound e.mat i z
  rw [e.count] at h
  exact card_pos.mp (by omega)

private lemma Origin.size (e : Origin H q z) (hi : i ≠ z) : (sites H q z i).card ≤ 4 := by
  have h := Six.equal_few e.mat (i:=i) (j:=z) (fun h => hi (e.rows h)) (gap H i z q)
    (D:=floorSet H i z) (fun r hr => le_antisymm (floor_mem.mp hr q) (floor_mem.mp (e.at_q i) r))
  rw [e.count] at h
  omega

private lemma Origin.incl (e : Origin H q z) (h : Edge H q i j) :
    sites H q z i ⊆ sites H q z j := by
  intro r hr
  obtain ⟨hn,he⟩ := e.site.mp hr
  exact e.site.mpr ⟨hn,le_antisymm ((h.le r).trans_eq he) (e.low j r)⟩

private lemma Origin.sum (e : Origin H q z) (hi : i ≠ z) :
    ∑ s ∈ sites H q z i, T H q z i s = -1 := by
  have he : ∑ s ∈ floorSet H i z, T H q z i s = 0 := by
    unfold T
    rw [← sum_div,low_sum7 e.mat _ _ hi,zero_div]
  have hh : T H q z i q = 1 := div_self (cnz7 e.mat _ _ _)
  rw [← e.insert_sites i,sum_insert (show q ∉ sites H q z i from notMem_erase _ _),hh] at he
  linear_combination he

private lemma Origin.one (e : Origin H q z) (hi : i ≠ z) (hh : sites H q z i = {s}) :
    T H q z i s = -1 := by
  have he := e.sum hi
  rwa [hh,sum_singleton] at he

private lemma Origin.short (e : Origin H q z) (he : (i,j) ∈ thin H q) :
    ∃ s, sites H q z i = {s} ∧ T H q z j s = 1 := by
  obtain ⟨h,hc⟩ := thin_mem.mp he
  have hi : i ≠ z := by
    rintro rfl
    exact e.toFull.asym h (e.bot _ h.1.symm)
  obtain ⟨s,hs,heq⟩ := two_support h hc
  have hsub : sites H q z i ⊆ {s} := by
    intro t ht
    obtain ⟨hn,ha⟩ := e.site.mp ht
    have hb := (e.site.mp (e.incl h ht)).2
    have hh := h.equal.mpr (ha.trans hb.symm)
    simp only [heq,mem_insert,mem_singleton] at hh
    exact mem_singleton.mpr (hh.resolve_left hn)
  have hh := eq_of_subset_of_card_le hsub (by rw [card_singleton]; exact card_pos.mpr (e.nonempty i))
  refine ⟨s,hh,?_⟩
  have hu := Six.pair_neg e.mat.transpose hs heq
  have hv := e.one hi hh
  rw [← T_trans e.mat] at hv ⊢
  unfold T at hv ⊢
  rw [hu,neg_div,neg_inj] at hv
  exact hv



private noncomputable def X (H : Matrix (ZMod 7) (ZMod 7) ℂ) (q z i s : ZMod 7) :=
  V H q i s - V H q z s

private lemma Origin.ge (e : Origin H q z) (i s) : 0 ≤ X H q z i s :=
  sub_nonneg.mpr (e.low i s)

private lemma Origin.level (e : Origin H q z) (hi : i ≠ z) (hs : s ≠ q) :
    i ∈ sites Hᵀ z q s ↔ X H q z i s = 0 := by
  rw [e.dual hs hi,e.site,and_iff_right hs,X,sub_eq_zero]

private lemma highX (H : Matrix (ZMod 7) (ZMod 7) ℂ) (q z s t i) :
    i ∈ floorSet Hᵀ t s ↔ ∀ j,
      X H q z j s - X H q z j t ≤ X H q z i s - X H q z i t := by
  simp only [floor_mem,gap,wt_transpose,X,V]
  exact forall_congr' fun j => by constructor <;> intro h <;> linarith

private noncomputable def omitted (H : Matrix (ZMod 7) (ZMod 7) ℂ) (q z s : ZMod 7) :=
  rest z \ sites Hᵀ z q s

private structure FourCol (H : Matrix (ZMod 7) (ZMod 7) ℂ) (q z s : ZMod 7) : Prop
    extends Origin H q z where
  ne : s ≠ q
  four : (sites Hᵀ z q s).card = 4

private lemma FourCol.size (f : FourCol H q z s) : (omitted H q z s).card = 2 := by
  rw [omitted,card_sdiff_of_subset (site_sub _ _ _ _),rest_size,f.four]

private lemma FourCol.mem (f : FourCol H q z s) : i ∈ omitted H q z s ↔ 0 < X H q z i s := by
  by_cases he : i = z
  · simp [he,omitted,rest_mem,X]
  rw [omitted,mem_sdiff,rest_mem,and_iff_right he,f.toOrigin.level he f.ne]
  exact ⟨fun h => (f.toOrigin.ge _ _).lt_of_ne (Ne.symm h),ne_of_gt⟩

private lemma FourCol.zero (f : FourCol H q z s) (hi : i ∉ omitted H q z s) :
    X H q z i s = 0 :=
  le_antisymm (le_of_not_gt fun h => hi (f.mem.mpr h)) (f.toOrigin.ge _ _)

private lemma FourCol.peak (f : FourCol H q z s) : floorSet Hᵀ q s = omitted H q z s := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (omitted H q z s).card by rw [f.size]; decide)
  apply eq_of_subset_of_card_le _ (f.size.le.trans (floor_bound f.mat.transpose _ _))
  intro t ht
  have hh := (floor_top _ _ _ _).mp ht x
  rw [f.mem]
  exact (f.mem.mp hx).trans_le (sub_le_sub hh le_rfl)

private lemma FourCol.eq (f : FourCol H q z s) (hi : i ∈ omitted H q z s)
    (hj : j ∈ omitted H q z s) : X H q z i s = X H q z j s := by
  rw [← f.peak] at hi hj
  unfold X
  rw [le_antisymm ((floor_top _ _ _ _).mp hj i) ((floor_top _ _ _ _).mp hi j)]

private lemma FourCol.equal_or_disjoint (f : FourCol H q z s) (g : FourCol H q z t)
    (hi : i ∈ omitted H q z s) (hj : i ∈ omitted H q z t) :
    omitted H q z s = omitted H q z t := by
  apply eq_of_subset_of_card_le _ (by rw [f.size,g.size])
  intro x hx
  by_contra hn
  have h₁ := f.eq hi hx
  have hx' := (f.mem.mp hx)
  have h₂ := g.mem.mp hj
  have h₃ := g.zero hn
  have xi : x ≠ i := fun h => hn (h.symm ▸ hj)
  have hsub : floorSet Hᵀ t s ⊆ {x} := by
    intro y hy
    have he := (highX H q z s t y).mp hy x
    have h₄ := g.toOrigin.ge y t
    by_cases h : y ∈ omitted H q z s
    · have hu : omitted H q z s = {x,i} := by
        symm
        apply eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr hi))
        rw [card_pair xi,f.size]
      rw [hu,mem_insert,mem_singleton] at h
      rw [mem_singleton]
      grind only
    have := f.zero h
    linarith
  have := (floor_bound f.mat.transpose t s).trans (card_le_card hsub)
  rw [card_singleton] at this
  contradiction

private lemma FourCol.separate (f : FourCol H q z s) (g : FourCol H q z t)
    (hne : s ≠ t) : Disjoint (omitted H q z s) (omitted H q z t) := by
  by_contra hn
  obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp hn
  have he := f.equal_or_disjoint g hx hy
  obtain ⟨i,j,ij,hij⟩ := card_eq_two.mp f.size
  have h₁ := Six.pair_neg f.mat ij (f.peak.trans hij)
  have h₂ := Six.pair_neg f.mat ij (g.peak.trans (he.symm.trans hij))
  have aux {s t} (f : FourCol H q z s) (g : FourCol H q z t)
      (hs : omitted H q z s = {i,j}) (ht : omitted H q z t = {i,j})
      (hi : X H q z i t < X H q z i s) : floorSet Hᵀ t s = {i,j} := by
    apply eq_of_subset_of_card_le _ (by rw [card_pair ij]; exact floor_bound f.mat.transpose _ _)
    intro x hx
    by_contra hn
    have hh := (highX H q z s t x).mp hx i
    rw [f.zero (by rwa [hs] : x ∉ _),g.zero (by rwa [ht] : x ∉ _)] at hh
    linarith
  have ht := he.symm.trans hij
  rcases lt_trichotomy (X H q z i t) (X H q z i s) with hh|hh|hh
  · apply mul_ne_zero ne_two_k7 (cnz7 f.mat i j t)
    linear_combination h₂ - h₁ + Six.pair_neg f.mat ij (aux f g hij ht hh)
  · apply hne
    apply f.cols
    have hi : i ∈ omitted H q z s := by rw [hij]; simp
    have hv (u) : X H q z u s = X H q z u t := by
      by_cases h : u ∈ omitted H q z s
      · rw [f.eq h hi,g.eq (he ▸ h) (he ▸ hi),hh]
      rw [f.zero h,g.zero (by rwa [← he])]
    funext u
    have hu := hv u
    have hz := hv 0
    simp only [wt_transpose]
    simp only [X,V,wt,f.mat.row0] at hu hz
    unfold wt
    linarith
  apply mul_ne_zero ne_two_k7 (cnz7 f.mat i j s)
  linear_combination h₁ - h₂ + Six.pair_neg f.mat ij (aux g f ht hij hh)



private lemma FourCol.other (f : FourCol H q z s) (g : FourCol H q z t) (hn : s ≠ t) :
    omitted H q z t ⊆ sites Hᵀ z q s := by
  intro i hi
  have hz := rest_mem.mp (mem_sdiff.mp hi).1
  exact (f.toOrigin.level hz f.ne).mpr (f.zero (disjoint_right.mp (f.separate g hn) hi))

private lemma FourCol.matching (f : FourCol H q z s) (g : FourCol H q z t) (hn : s ≠ t)
    (hij : i ≠ j) (he : omitted H q z t = {i,j}) : T H q z i s = T H q z j s := by
  have ht : floorSet Hᵀ s t = {i,j} := by
    rw [← he]
    apply eq_of_subset_of_card_le _ (by rw [g.size]; exact floor_bound f.mat.transpose _ _)
    intro x hx
    by_contra h
    have hu := (highX H q z t s x).mp hx i
    have hi : i ∈ omitted H q z t := by rw [he]; simp
    have hv := g.mem.mp hi
    rw [g.zero h,f.zero (disjoint_right.mp (f.separate g hn) hi)] at hu
    have := f.toOrigin.ge x s
    linarith
  have h₁ := Six.pair_neg f.mat hij ht
  have h₂ := Six.pair_neg f.mat hij (g.peak.trans he)
  rw [← T_trans f.mat,← T_trans f.mat]
  have hv := cross_codes f.mat i j q s
  rw [h₁,h₂,div_self (neg_ne_zero.mpr (cnz7 f.mat _ _ _)),div_eq_one_iff_eq
    (cnz7 f.mat.transpose _ _ _)] at hv
  unfold T
  rw [hv]

private lemma FourCol.signs (f : FourCol H q z s) (g : FourCol H q z t) (hn : s ≠ t)
    (hi : i ∈ omitted H q z t) (he : T H q z i s = -1) :
    ∀ x ∈ sites Hᵀ z q s, T H q z x s ≠ 1 := by
  obtain ⟨u,v,huv,hu⟩ := card_eq_two.mp g.size
  have hv := f.matching g hn huv hu
  have hh (x) (hx : x ∈ omitted H q z t) : T H q z x s = -1 := by
    simp only [hu,mem_insert,mem_singleton] at hi hx
    grind only
  have hs := f.other g hn
  obtain ⟨a,b,hab,ha⟩ := card_eq_two.mp (show (sites Hᵀ z q s \ omitted H q z t).card = 2 by
    rw [card_sdiff_of_subset hs,f.four,g.size])
  have hx := f.toOrigin.transp.sum f.ne
  have hm (x) : T Hᵀ z q s x = T H q z x s := T_trans f.mat _ _ _ _
  simp_rw [hm] at hx
  rw [← sum_sdiff hs,sum_eq_card_nsmul hh,g.size,ha,sum_pair hab] at hx
  have hs' : T H q z a s + T H q z b s = 1 := by
    rw [nsmul_eq_mul,Nat.cast_ofNat] at hx
    linear_combination hx
  intro x hxh
  by_cases h : x ∈ omitted H q z t
  · rw [hh _ h]
    intro he'
    apply ne_two_k7
    linear_combination -he'
  have hw := mem_sdiff.mpr ⟨hxh,h⟩
  simp only [ha,mem_insert,mem_singleton] at hw
  rcases hw with rfl|rfl
  · intro he'
    apply T_nz f.mat q z b s
    linear_combination hs' - he'
  intro he'
  apply T_nz f.mat q z a s
  linear_combination hs' - he'

private lemma FourCol.target (f : FourCol H q z s) (g : FourCol H q z t) (hn : s ≠ t)
    (hi : i ∈ omitted H q z t) (h : (i,j) ∈ thin H q) : j = z := by
  obtain ⟨u,hu,he⟩ := f.toOrigin.short h
  have hiz := rest_mem.mp (mem_sdiff.mp hi).1
  have hs := (f.toOrigin.dual f.ne hiz).mp (f.other g hn hi)
  rw [hu,mem_singleton] at hs
  subst u
  by_contra hj
  have hv := f.toOrigin.incl (thin_mem.mp h).1 (show s ∈ sites H q z i by rw [hu]; simp)
  exact f.signs g hn hi (f.toOrigin.one hiz hu) _ ((f.toOrigin.dual f.ne hj).mpr hv) he



private noncomputable def pred7 (H : Matrix (ZMod 7) (ZMod 7) ℂ) (q z i : ZMod 7) :=
  (lower H q i).erase z

private lemma pred_mem : j ∈ pred7 H q z i ↔ j ≠ z ∧ Edge H q i j := by
  rw [pred7,mem_erase,lower_mem]

private lemma pred_sub (H : Matrix (ZMod 7) (ZMod 7) ℂ) (q z i) :
    pred7 H q z i ⊆ rest z := fun _ hj => rest_mem.mpr (pred_mem.mp hj).1

private lemma Origin.order (e : Origin H q z) (_hi : i ≠ z) (h : j ∈ pred7 H q z i) :
    (pred7 H q z j).card < (pred7 H q z i).card := by
  have he := (pred_mem.mp h).2
  apply card_lt_card
  constructor
  · intro x hx
    obtain ⟨hn,hx⟩ := pred_mem.mp hx
    exact pred_mem.mpr ⟨hn,(e.toFull.chain he hx).1⟩
  exact fun hh => (pred_mem.mp (hh h)).2.1 rfl

private lemma Origin.closed (e : Origin H q z) (hi : i ≠ z) (hs : s ∈ sites H q z i) :
    insert i (pred7 H q z i) ⊆ sites Hᵀ z q s := by
  apply insert_subset ((e.dual (site_ne hs) hi).mpr hs)
  intro j h
  obtain ⟨hj,hij⟩ := pred_mem.mp h
  exact (e.dual (site_ne hs) hj).mpr (e.incl hij hs)

private lemma pred_not (H : Matrix (ZMod 7) (ZMod 7) ℂ) (q z i) : i ∉ pred7 H q z i :=
  fun h => (pred_mem.mp h).2.1 rfl

private lemma Origin.degree (e : Origin H q z) (hi : i ≠ z) : (pred7 H q z i).card ≤ 3 := by
  obtain ⟨s,hs⟩ := e.nonempty i
  have hh := (card_le_card (e.closed hi hs)).trans (e.transp.size (site_ne hs))
  rw [card_insert_of_notMem (pred_not _ _ _ _)] at hh
  omega

private lemma Origin.three (e : Origin H q z) (hi : i ≠ z)
    (h : (pred7 H q z i).card = 3) :
    ∃ s, FourCol H q z s ∧ sites Hᵀ z q s = insert i (pred7 H q z i) := by
  obtain ⟨s,hs⟩ := e.nonempty i
  have hh : (insert i (pred7 H q z i)).card = 4 := by rw [card_insert_of_notMem (pred_not _ _ _ _),h]
  have he := eq_of_subset_of_card_le (e.closed hi hs) ((e.transp.size (site_ne hs)).trans_eq hh.symm)
  exact ⟨s,⟨e,site_ne hs,he ▸ hh⟩,he.symm⟩

private noncomputable def heavy (H : Matrix (ZMod 7) (ZMod 7) ℂ) (q z : ZMod 7) :=
  (rest z).filter fun i => (pred7 H q z i).card = 3

private noncomputable def minima (H : Matrix (ZMod 7) (ZMod 7) ℂ) (q z : ZMod 7) :=
  (rest z).filter fun i => (pred7 H q z i).card = 0

private lemma min_mem : i ∈ minima H q z ↔ i ≠ z ∧ (pred7 H q z i).card = 0 := by
  rw [minima,mem_filter,rest_mem]

private lemma heavy_mem : i ∈ heavy H q z ↔ i ≠ z ∧ (pred7 H q z i).card = 3 := by
  rw [heavy,mem_filter,rest_mem]

private lemma Origin.extremal (e : Origin H q z) (hi : i ≠ z)
    (hh : (pred7 H q z i).card = 3) (hj : j ∈ heavy H q z)
    (he : sites Hᵀ z q s = insert i (pred7 H q z i)) (_hs : s ≠ q) (hn : j ≠ i) :
    j ∈ omitted H q z s := by
  obtain ⟨hj,hc⟩ := heavy_mem.mp hj
  apply mem_sdiff.mpr
  refine ⟨rest_mem.mpr hj,?_⟩
  rw [he,mem_insert]
  intro h
  have := e.order hi (h.resolve_left hn)
  omega

private def TwoLarge (H : Matrix (ZMod 7) (ZMod 7) ℂ) (q z : ZMod 7) : Prop :=
  ∃ s t, s ≠ t ∧ FourCol H q z s ∧ FourCol H q z t

private lemma Origin.limit (e : Origin H q z) (h : 2 ≤ (heavy H q z).card) :
    TwoLarge H q z ∧ (heavy H q z).card ≤ 2 := by
  obtain ⟨i,hi,j,hj,ij⟩ := one_lt_card.mp h
  obtain ⟨h₁,h₂⟩ := heavy_mem.mp hi
  obtain ⟨h₃,h₄⟩ := heavy_mem.mp hj
  obtain ⟨s,f,hs⟩ := e.three h₁ h₂
  obtain ⟨t,g,ht⟩ := e.three h₃ h₄
  have hn : s ≠ t := by
    rintro rfl
    have hh := e.extremal h₁ h₂ hj hs f.ne ij.symm
    exact (mem_sdiff.mp hh).2 (by rw [ht]; simp)
  refine ⟨⟨s,t,hn,f,g⟩,?_⟩
  have hsub : heavy H q z ⊆ {i,j} := by
    intro x hx
    by_contra h
    simp only [mem_insert,mem_singleton,not_or] at h
    exact disjoint_left.mp (f.separate g hn) (e.extremal h₁ h₂ hx hs f.ne h.1)
      (e.extremal h₃ h₄ hx ht g.ne h.2)
  exact (card_le_card hsub).trans card_le_two

private lemma Origin.edge_count (e : Origin H q z) :
    (edges H q).card = 6 + ∑ i ∈ rest z, (pred7 H q z i).card := by
  let F := fun i => (lower H q i).image (fun j => (i,j))
  have he : edges H q = (rest z).biUnion F := by
    ext ⟨i,j⟩
    rw [edge_mem,mem_biUnion]
    constructor
    · intro h
      have hi : i ≠ z := by rintro rfl; exact e.toFull.asym h (e.bot _ h.1.symm)
      exact ⟨i,rest_mem.mpr hi,mem_image.mpr ⟨j,lower_mem.mpr h,rfl⟩⟩
    rintro ⟨x,_,h⟩
    obtain ⟨y,hy,hxy⟩ := mem_image.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hxy
    exact lower_mem.mp hy
  have hd : (↑(rest z) : Set (ZMod 7)).PairwiseDisjoint F := by
    intro x _ y _ h
    apply disjoint_left.mpr
    rintro p hp hq
    obtain ⟨a,_,ha⟩ := mem_image.mp hp
    obtain ⟨b,_,hb⟩ := mem_image.mp hq
    exact h (Prod.mk.inj (ha.trans hb.symm)).1
  have hf (x) (hx : x ∈ rest z) : (F x).card = 1 + (pred7 H q z x).card := by
    have hz := lower_mem.mpr (e.bot _ (rest_mem.mp hx))
    rw [show (F x).card = (lower H q x).card from card_image_of_injective _
      (fun _ _ h => (Prod.mk.inj h).2),pred7,card_erase_of_mem hz]
    have := card_pos.mpr ⟨z,hz⟩
    omega
  rw [he,card_biUnion hd,sum_congr rfl hf,sum_add_distrib,sum_const,rest_size,smul_eq_mul,mul_one]



private lemma Origin.cover_min (e : Origin H q z) (hs : s ≠ q) :
    ∃ i ∈ minima H q z, s ∈ sites H q z i := by
  obtain ⟨i,hi,hl⟩ := exists_min_image (sites Hᵀ z q s) (fun i => (pred7 H q z i).card)
    (e.transp.nonempty s)
  have hn := site_ne hi
  have h := (e.dual hs hn).mp hi
  refine ⟨i,min_mem.mpr ⟨hn,?_⟩,h⟩
  by_contra! hc
  obtain ⟨j,hj⟩ := card_pos.mp (Nat.pos_of_ne_zero hc)
  exact (e.order hn hj).not_ge (hl j (e.closed hn h (mem_insert_of_mem hj)))

private lemma Origin.nmin (e : Origin H q z) : 2 ≤ (minima H q z).card := by
  obtain ⟨s,hs⟩ := card_pos.mp (show 0 < (rest q).card by rw [rest_size]; decide)
  obtain ⟨i,hi,_⟩ := e.cover_min (rest_mem.mp hs)
  by_contra! hc
  have h : rest q ⊆ sites H q z i := by
    intro r hr
    obtain ⟨j,hj,hh⟩ := e.cover_min (rest_mem.mp hr)
    exact (card_le_one.mp (by omega : (minima H q z).card ≤ 1) j hj i hi) ▸ hh
  have hw := (card_le_card h).trans (e.size (min_mem.mp hi).1)
  rw [rest_size] at hw
  omega

private lemma Origin.degree_total (e : Origin H q z) :
    (edges H q).card + 2 * (minima H q z).card ≤ 18 + (heavy H q z).card ∧
    ((edges H q).card + 2 * (minima H q z).card = 18 + (heavy H q z).card →
      ∀ i, i ≠ z → (pred7 H q z i).card ≠ 1) := by
  let d := fun i => (pred7 H q z i).card
  let f := fun i => d i + 2 * (if d i = 0 then 1 else 0)
  let g := fun i => 2 + (if d i = 3 then 1 else 0)
  have he (i) (hi : i ∈ rest z) : f i ≤ g i := by
    have hh : d i ≤ 3 := e.degree (rest_mem.mp hi)
    unfold f g
    split_ifs <;> omega
  have hf : (edges H q).card + 2 * (minima H q z).card = 6 + ∑ i ∈ rest z, f i := by
    rw [e.edge_count,minima,card_filter]
    simp only [f,d,sum_add_distrib,← mul_sum,add_assoc]
  have hg : 18 + (heavy H q z).card = 6 + ∑ i ∈ rest z, g i := by
    rw [heavy,card_filter]
    simp only [g,d,sum_add_distrib,sum_const,rest_size,smul_eq_mul,← add_assoc]
  rw [hf,hg]
  refine ⟨Nat.add_le_add_left (sum_le_sum he) _,?_⟩
  intro eq i hi h
  have hs : f i < g i := by unfold f g d; rw [h]; decide
  have := sum_lt_sum he ⟨i,rest_mem.mpr hi,hs⟩
  omega



private lemma Origin.max_edges (e : Origin H q z) : (edges H q).card ≤ 16 := by
  have h := e.degree_total.1
  have := e.nmin
  by_cases hm : 2 ≤ (heavy H q z).card
  · have := (e.limit hm).2
    omega
  omega

private lemma Origin.both_min (e : Origin H q z) (hm : (minima H q z).card = 2)
    (hd : ∀ i, i ≠ z → (pred7 H q z i).card ≠ 1)
    (hs : s ≠ q) (hi : i ∈ sites Hᵀ z q s) (hn : i ∉ minima H q z) :
    minima H q z ⊆ sites Hᵀ z q s := by
  obtain ⟨j,hj,hl⟩ := exists_min_image (sites Hᵀ z q s \ minima H q z)
    (fun j => (pred7 H q z j).card) ⟨i,mem_sdiff.mpr ⟨hi,hn⟩⟩
  obtain ⟨hj,hjn⟩ := mem_sdiff.mp hj
  have hz := site_ne hj
  have hsub : pred7 H q z j ⊆ sites Hᵀ z q s := by
    intro x hx
    exact e.closed hz ((e.dual hs hz).mp hj) (mem_insert_of_mem hx)
  have ht : pred7 H q z j ⊆ minima H q z := by
    intro x hx
    by_contra he
    exact (e.order hz hx).not_ge (hl x (mem_sdiff.mpr ⟨hsub hx,he⟩))
  have he := hd _ hz
  have h0 : (pred7 H q z j).card ≠ 0 := fun h => hjn (min_mem.mpr ⟨hz,h⟩)
  rwa [← eq_of_subset_of_card_le ht (by omega)]

private lemma Origin.two_cols (e : Origin H q z) (hm : (minima H q z).card = 2)
    (hd : ∀ i, i ≠ z → (pred7 H q z i).card ≠ 1) : TwoLarge H q z := by
  obtain ⟨x,y,xy,hxy⟩ := card_eq_two.mp hm
  have hx : x ≠ z := (min_mem.mp (show x ∈ minima H q z by rw [hxy]; simp)).1
  have hy : y ≠ z := (min_mem.mp (show y ∈ minima H q z by rw [hxy]; simp)).1
  let Y := sites H q z x ∩ sites H q z y
  have hcard : Y.card ≤ 2 := by
    have hu : rest q ⊆ sites H q z x ∪ sites H q z y := by
      intro u hu
      obtain ⟨j,hj,h⟩ := e.cover_min (rest_mem.mp hu)
      simp only [hxy,mem_insert,mem_singleton] at hj
      rcases hj with rfl|rfl
      · exact mem_union_left _ h
      exact mem_union_right _ h
    have hw := card_le_card hu
    rw [rest_size] at hw
    have := card_union_add_card_inter (sites H q z x) (sites H q z y)
    have := e.size hx
    have := e.size hy
    unfold Y
    omega
  have hall (i) (hi : i ∈ rest z \ minima H q z) : ∃ s ∈ Y, i ∈ sites Hᵀ z q s := by
    obtain ⟨s,hs⟩ := e.nonempty i
    obtain ⟨hh,hn⟩ := mem_sdiff.mp hi
    have he := site_ne hs
    have hh' := (e.dual he (rest_mem.mp hh)).mpr hs
    have hf := e.both_min hm hd he hh' hn
    rw [hxy] at hf
    exact ⟨s,mem_inter.mpr ⟨(e.dual he hx).mp (hf (by simp)),(e.dual he hy).mp
      (hf (by simp))⟩,hh'⟩
  have hc : (rest z \ minima H q z).card = 4 := by
    rw [card_sdiff_of_subset (show minima H q z ⊆ rest z from filter_subset _ _),rest_size,hm]
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (rest z \ minima H q z).card by omega)
  obtain ⟨u,hu,_⟩ := hall _ ha
  obtain ⟨s,t,hs,ht,hsub⟩ : ∃ s t, s ∈ Y ∧ t ∈ Y ∧ Y ⊆ {s,t} := by
    rcases hcard.eq_or_lt with he|he
    · obtain ⟨s,t,_,hh⟩ := card_eq_two.mp he
      exact ⟨s,t,by simp [hh]⟩
    exact ⟨u,u,hu,hu,fun v hv => mem_insert.mpr
      (.inl (card_le_one.mp (by omega : Y.card ≤ 1) v hv u hu))⟩
  have hn (w) (hw : w ∈ Y) := site_ne (mem_inter.mp hw).1
  have hmin (w) (hw : w ∈ Y) : minima H q z ⊆ sites Hᵀ z q w := by
    rw [hxy]
    exact insert_subset ((e.dual (hn w hw) hx).mpr (mem_inter.mp hw).1)
      (singleton_subset_iff.mpr ((e.dual (hn w hw) hy).mpr (mem_inter.mp hw).2))
  have hu' : rest z ⊆ sites Hᵀ z q s ∪ sites Hᵀ z q t := by
    intro i hi
    by_cases h : i ∈ minima H q z
    · exact mem_union_left _ (hmin _ hs h)
    obtain ⟨v,hv,h'⟩ := hall _ (mem_sdiff.mpr ⟨hi,h⟩)
    have hw := hsub hv
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl
    · exact mem_union_left _ h'
    exact mem_union_right _ h'
  have h₁ := card_le_card hu'
  rw [rest_size] at h₁
  have h₂ := card_le_card (subset_inter (hmin _ hs) (hmin _ ht))
  have h₃ := card_union_add_card_inter (sites Hᵀ z q s) (sites Hᵀ z q t)
  have h₄ := e.transp.size (hn _ hs)
  have h₅ := e.transp.size (hn _ ht)
  refine ⟨s,t,?_,⟨e,hn _ hs,by omega⟩,⟨e,hn _ ht,by omega⟩⟩
  rintro rfl
  rw [union_self] at h₁
  omega

private lemma Origin.fifteen (e : Origin H q z) (hp : 15 ≤ (edges H q).card) : TwoLarge H q z := by
  by_cases h : 2 ≤ (heavy H q z).card
  · exact (e.limit h).1
  have hh := e.degree_total
  have := e.nmin
  exact e.two_cols (by omega) (hh.2 (by omega))



private lemma Origin.thin_src (e : Origin H q z) (h : (i,j) ∈ thin H q) : i ≠ z := by
  have hh := (thin_mem.mp h).1
  rintro rfl
  exact e.toFull.asym hh (e.bot _ hh.1.symm)

private lemma Origin.cheap (e : Origin H q z) (hc : (costly H q).card = 0) (hi : i ≠ z) :
    (sites H q z i).card ≤ 2 := by
  by_contra! h
  have hh : (i,z) ∈ costly H q := mem_filter.mpr ⟨edge_mem.mpr (e.bot _ hi),by
    change 4 ≤ (floorSet H i z).card
    rw [e.count]
    omega⟩
  exact (card_pos.mpr ⟨_,hh⟩).ne' hc

private lemma Corner.no_two (e : Corner H q z) : ¬TwoLarge H q z := by
  rintro ⟨s,t,hn,f,g⟩
  let A := omitted H q z s ∪ omitted H q z t
  have sub : thin H q ⊆ A ×ˢ {z} := by
    rintro ⟨i,j⟩ h
    have hi := e.origin.thin_src h
    obtain ⟨u,hu,_⟩ := e.origin.short h
    have hor : i ∈ A := by
      by_cases hs : i ∈ sites Hᵀ z q s
      · refine mem_union_right _ (mem_sdiff.mpr ⟨rest_mem.mpr hi,fun ht => ?_⟩)
        have h₁ := (e.origin.dual f.ne hi).mp hs
        have h₂ := (e.origin.dual g.ne hi).mp ht
        rw [hu,mem_singleton] at h₁ h₂
        exact hn (h₁.trans h₂.symm)
      exact mem_union_left _ (mem_sdiff.mpr ⟨rest_mem.mpr hi,hs⟩)
    refine mem_product.mpr ⟨hor,mem_singleton.mpr ?_⟩
    rcases mem_union.mp hor with h'|h'
    · exact g.target f hn.symm h' h
    exact f.target g hn h' h
  have ha : (A ×ˢ {z}).card = 4 := by
    rw [card_product,card_singleton,mul_one]
    unfold A
    rw [card_union_of_disjoint (f.separate g hn),f.size,g.size]
  have hw := e.toDense.bound
  have he := e.origin.max_edges
  have hh := card_le_card sub
  have hall := eq_of_subset_of_card_le sub (by omega)
  have hc : (costly H q).card = 0 := by omega
  obtain ⟨u,hu⟩ : ∃ u, u ∈ rest q ∧ u ∉ ({s,t} : Finset _) := by
    by_contra! h
    have hb := (card_le_card (show rest q ⊆ {s,t} from h)).trans card_le_two
    rw [rest_size] at hb
    omega
  have hn' := rest_mem.mp hu.1
  obtain ⟨i,hi⟩ := e.origin.transp.nonempty u
  have hiz := site_ne hi
  have hsi := (e.origin.dual hn' hiz).mp hi
  by_cases h : i ∈ A
  · have h' : (i,z) ∈ thin H q := by rw [hall]; exact mem_product.mpr ⟨h,mem_singleton_self _⟩
    obtain ⟨v,hv,_⟩ := e.origin.short h'
    rw [hv,mem_singleton] at hsi
    subst v
    apply hu.2
    rcases mem_union.mp h with hm|hm
    · have := (e.origin.dual g.ne hiz).mp (g.other f hn.symm hm)
      rw [hv,mem_singleton] at this
      simp [this]
    have := (e.origin.dual f.ne hiz).mp (f.other g hn hm)
    rw [hv,mem_singleton] at this
    simp [this]
  have hst : ({s,t} : Finset _) ⊆ sites H q z i := by
    have hi' := rest_mem.mpr hiz
    exact insert_subset ((e.origin.dual f.ne hiz).mp (by
      by_contra hh
      exact h (mem_union_left _ (mem_sdiff.mpr ⟨hi',hh⟩))))
      (singleton_subset_iff.mpr ((e.origin.dual g.ne hiz).mp (by
        by_contra hh
        exact h (mem_union_right _ (mem_sdiff.mpr ⟨hi',hh⟩)))))
  exact hu.2 ((eq_of_subset_of_card_le hst (by rw [card_pair hn]; exact e.origin.cheap hc hiz)).symm ▸ hsi)

private lemma Corner.minimum (e : Corner H q z) :
    8 ≤ (thin H q).card ∧ ((thin H q).card ≤ 8 → (costly H q).card = 0) := by
  have hp : (edges H q).card < 15 := lt_of_not_ge (fun h => e.no_two (e.origin.fifteen h))
  have hh := e.toDense.bound
  omega



/- A row with a zero at a non-anchor position, and the two-term edges starting from such rows and
not ending at z. -/
private noncomputable def solo (H : Matrix (ZMod 7) (ZMod 7) ℂ) (q z : ZMod 7) :=
  (rest z).filter fun i => (sites H q z i).card = 1

private noncomputable def wide (H : Matrix (ZMod 7) (ZMod 7) ℂ) (q z : ZMod 7) :=
  rest z \ solo H q z

private noncomputable def dest (H : Matrix (ZMod 7) (ZMod 7) ℂ) (q z i : ZMod 7) :=
  (rest z).filter fun j => (i,j) ∈ thin H q

private lemma solo_mem : i ∈ solo H q z ↔ i ≠ z ∧ ∃ s, sites H q z i = {s} := by
  rw [solo,mem_filter,rest_mem,card_eq_one]

private lemma wide_mem : i ∈ wide H q z ↔ i ≠ z ∧ i ∉ solo H q z := by
  rw [wide,mem_sdiff,rest_mem]

private lemma dest_mem : j ∈ dest H q z i ↔ j ≠ z ∧ (i,j) ∈ thin H q := by
  rw [dest,mem_filter,rest_mem]

private lemma wide_card (H : Matrix (ZMod 7) (ZMod 7) ℂ) (q z) :
    (wide H q z).card + (solo H q z).card = 6 := by
  rw [wide,card_sdiff_add_card_eq_card (show solo H q z ⊆ rest z from filter_subset _ _),rest_size]

private lemma solo_site (hi : i ∈ solo H q z) (hs : s ∈ sites H q z i) :
    sites H q z i = {s} := by
  obtain ⟨_,t,ht⟩ := solo_mem.mp hi
  rw [ht,mem_singleton] at hs
  rw [ht,hs]

private lemma Origin.dest_info (e : Origin H q z) (hs : s ∈ sites H q z i)
    (h : j ∈ dest H q z i) :
    j ∈ (sites Hᵀ z q s).erase i ∧ T H q z j s = 1 ∧ j ∈ wide H q z := by
  obtain ⟨hj,he⟩ := dest_mem.mp h
  obtain ⟨u,hu,hv⟩ := e.short he
  have hh := (thin_mem.mp he).1
  have ht := e.incl hh hs
  have hn := site_ne hs
  rw [hu,mem_singleton] at hs
  subst u
  refine ⟨mem_erase.mpr ⟨hh.1.symm,(e.dual hn hj).mpr ht⟩,hv,wide_mem.mpr ⟨hj,fun h => ?_⟩⟩
  have h₁ := e.one hj (solo_site h ht)
  apply ne_two_k7
  linear_combination h₁ - hv

private lemma Origin.thin_bound (e : Origin H q z) : (thin H q).card ≤
    (solo H q z).card + ∑ i ∈ solo H q z, (dest H q z i).card := by
  let F := fun i => (insert z (dest H q z i)).image (fun j => (i,j))
  have he : thin H q ⊆ (solo H q z).biUnion F := by
    rintro ⟨i,j⟩ h
    obtain ⟨u,hu,_⟩ := e.short h
    refine mem_biUnion.mpr ⟨i,solo_mem.mpr ⟨e.thin_src h,u,hu⟩,
      mem_image.mpr ⟨j,mem_insert.mpr ?_,rfl⟩⟩
    by_cases hj : j = z
    · exact .inl hj
    exact .inr (dest_mem.mpr ⟨hj,h⟩)
  have hf (i) (_ : i ∈ solo H q z) : (F i).card ≤ 1 + (dest H q z i).card := by
    unfold F
    apply card_image_le.trans
    rw [card_insert_of_notMem (show z ∉ dest H q z i from fun h => (dest_mem.mp h).1 rfl),add_comm]
  have hh := (card_le_card he).trans (card_biUnion_le.trans (sum_le_sum hf))
  simpa only [sum_add_distrib,sum_const,smul_eq_mul,mul_one] using hh

private lemma Origin.sum_col (e : Origin H q z) (hs : s ≠ q) :
    ∑ i ∈ sites Hᵀ z q s, T H q z i s = -1 := by
  have h := e.transp.sum hs
  simpa only [T_trans e.mat] using h

private lemma Origin.leftover (e : Origin H q z) (hi : i ∈ solo H q z)
    (hs : s ∈ sites H q z i) (hd : (dest H q z i).Nonempty) :
    dest H q z i ⊂ (sites Hᵀ z q s).erase i := by
  refine ⟨fun _ h => (e.dest_info hs h).1,fun hh => ?_⟩
  have hz := (solo_mem.mp hi).1
  have hc := sum_erase_add (sites Hᵀ z q s) (fun j => T H q z j s)
    ((e.dual (site_ne hs) hz).mpr hs)
  rw [e.sum_col (site_ne hs),e.one hz (solo_site hi hs),
    sum_eq_card_nsmul (fun j h => (e.dest_info hs (hh h)).2.1),nsmul_eq_mul,mul_one] at hc
  obtain ⟨j,hj⟩ := hd
  apply card_unit7 ⟨j,(e.dest_info hs hj).1⟩ (notMem_erase i _)
  linear_combination hc

private lemma Origin.max_dest (e : Origin H q z) (hi : i ∈ solo H q z) :
    (dest H q z i).card ≤ 2 := by
  obtain ⟨s,hs⟩ := e.nonempty i
  by_cases hh : 0 < (dest H q z i).card
  · have h := card_lt_card (e.leftover hi hs (card_pos.mp hh))
    rw [card_erase_of_mem ((e.dual (site_ne hs) (solo_mem.mp hi).1).mpr hs)] at h
    have := e.transp.size (site_ne hs)
    omega
  omega



private lemma Origin.double_dest (e : Origin H q z) (hi : i ∈ solo H q z)
    (hc : (dest H q z i).card = 2) (hs : s ∈ sites H q z i) :
    FourCol H q z s ∧ (sites Hᵀ z q s).erase i ⊆ wide H q z := by
  have hz := (solo_mem.mp hi).1
  have hn := site_ne hs
  have hmem := (e.dual hn hz).mpr hs
  have hsub := e.leftover hi hs (card_pos.mp (by omega))
  have hlt := card_lt_card hsub
  have h₁ := e.transp.size hn
  have h₂ := card_erase_of_mem hmem
  refine ⟨⟨e,hn,by omega⟩,?_⟩
  obtain ⟨x,hx⟩ := card_eq_one.mp (show ((sites Hᵀ z q s).erase i \ dest H q z i).card = 1 by
    rw [card_sdiff_of_subset hsub.1]; omega)
  intro j hj
  by_cases h : j ∈ dest H q z i
  · exact (e.dest_info hs h).2.2
  have h' := mem_sdiff.mpr ⟨hj,h⟩
  rw [hx,mem_singleton] at h'
  subst x
  have hj' := (mem_erase.mp hj).2
  have hjz := site_ne hj'
  refine wide_mem.mpr ⟨hjz,fun hm => ?_⟩
  have ht := sum_erase_add (sites Hᵀ z q s) (fun j => T H q z j s) hmem
  rw [e.sum_col hn,e.one hz (solo_site hi hs),← sum_sdiff hsub.1,hx,sum_singleton,
    e.one hjz (solo_site hm ((e.dual hn hjz).mp hj')),
    sum_eq_card_nsmul (fun j h => (e.dest_info hs h).2.1),hc,nsmul_eq_mul,Nat.cast_ofNat] at ht
  apply one_ne_zero (α:=k7)
  linear_combination ht

private lemma Corner.few_dest (e : Corner H q z) (hi : i ∈ solo H q z) :
    (dest H q z i).card ≤ 1 := by
  by_contra! hh
  have he := e.origin
  obtain ⟨s,hs⟩ := he.nonempty i
  obtain ⟨f,hf⟩ := he.double_dest hi (le_antisymm (he.max_dest hi) hh) hs
  have hw := card_le_card hf
  rw [card_erase_of_mem ((he.dual f.ne (solo_mem.mp hi).1).mpr hs),f.four] at hw
  have hd (j) (hj : j ∈ (solo H q z).erase i) : (dest H q z j).card ≤ 1 := by
    obtain ⟨hn,hj⟩ := mem_erase.mp hj
    by_contra! hj'
    obtain ⟨t,ht⟩ := he.nonempty j
    obtain ⟨g,_⟩ := he.double_dest hj (le_antisymm (he.max_dest hj) hj') ht
    by_cases hst : s = t
    · subst t
      exact (wide_mem.mp (hf (mem_erase.mpr ⟨hn,(he.dual f.ne (solo_mem.mp hj).1).mpr ht⟩))).2 hj
    exact e.no_two ⟨s,t,hst,f,g⟩
  have hsum := sum_le_card_nsmul _ _ _ hd
  rw [smul_eq_mul,mul_one,card_erase_of_mem hi] at hsum
  have ht := he.thin_bound
  rw [← sum_erase_add _ _ hi] at ht
  have := he.max_dest hi
  have := wide_card H q z
  have := e.minimum.1
  omega



private noncomputable def pool (H : Matrix (ZMod 7) (ZMod 7) ℂ) (q z : ZMod 7) :=
  (wide H q z).biUnion (sites H q z)

private noncomputable def busy (H : Matrix (ZMod 7) (ZMod 7) ℂ) (q z : ZMod 7) :=
  (solo H q z).filter fun i => sites H q z i ⊆ pool H q z

private lemma busy_mem : i ∈ busy H q z ↔ i ∈ solo H q z ∧ sites H q z i ⊆ pool H q z :=
  mem_filter

private lemma Corner.four_solo (e : Corner H q z) :
    4 ≤ (solo H q z).card ∧ (pool H q z).card ≤ 4 := by
  have h := sum_le_card_nsmul (solo H q z) (fun i => (dest H q z i).card) 1
    (fun _ hi => e.few_dest hi)
  rw [smul_eq_mul,mul_one] at h
  have hh := e.origin.thin_bound
  have hm := e.minimum
  have hn := wide_card H q z
  refine ⟨by omega,?_⟩
  by_cases hs : (solo H q z).card ≤ 4
  · have hc := hm.2 (by omega)
    have := card_biUnion_le_card_mul (wide H q z) (sites H q z) 2
      (fun _ hi => e.origin.cheap hc (wide_mem.mp hi).1)
    unfold pool
    omega
  have := card_biUnion_le_card_mul (wide H q z) (sites H q z) 4
    (fun _ hi => e.origin.size (wide_mem.mp hi).1)
  unfold pool
  omega

private lemma Corner.outside (e : Corner H q z) :
    (busy H q z).card + 2 ≤ (solo H q z).card := by
  let F := solo H q z \ busy H q z
  have h : rest q ⊆ pool H q z ∪ F.biUnion (sites H q z) := by
    intro s hs
    obtain ⟨i,hi⟩ := e.origin.transp.nonempty s
    have hn := site_ne hi
    have ht := (e.origin.dual (rest_mem.mp hs) hn).mp hi
    by_cases hw : i ∈ solo H q z
    · by_cases hb : i ∈ busy H q z
      · exact mem_union_left _ ((busy_mem.mp hb).2 ht)
      exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_sdiff.mpr ⟨hw,hb⟩,ht⟩)
    exact mem_union_left _ (mem_biUnion.mpr ⟨i,wide_mem.mpr ⟨hn,hw⟩,ht⟩)
  have hc := (card_le_card h).trans (card_union_le _ _)
  rw [rest_size] at hc
  have he := card_biUnion_le_card_mul F (sites H q z) 1
    (fun _ hi => (mem_filter.mp (mem_sdiff.mp hi).1).2.le)
  have hF : F.card + (busy H q z).card = (solo H q z).card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  have := e.four_solo.2
  omega

private lemma Origin.dest_busy (e : Origin H q z) (hi : i ∈ solo H q z)
    (hj : j ∈ dest H q z i) : i ∈ busy H q z := by
  apply busy_mem.mpr
  refine ⟨hi,fun s hs => ?_⟩
  have h := (e.dest_info hs hj).2.2
  exact mem_biUnion.mpr ⟨j,h,e.incl (thin_mem.mp (dest_mem.mp hj).2).1 hs⟩

private lemma Corner.range_busy (e : Corner H q z) :
    (wide H q z).card = 1 ∧ (busy H q z).card = 3 ∧
    ∀ i ∈ busy H q z, (dest H q z i).Nonempty := by
  have hsum : ∑ i ∈ solo H q z, (dest H q z i).card =
      ∑ i ∈ busy H q z, (dest H q z i).card := by
    symm
    apply sum_subset (show busy H q z ⊆ solo H q z from filter_subset _ _)
    intro i hi h
    exact card_eq_zero.mpr (eq_empty_of_forall_notMem (fun _ hj => h (e.origin.dest_busy hi hj)))
  have h := e.origin.thin_bound
  rw [hsum] at h
  have he (i) (hi : i ∈ busy H q z) := e.few_dest (busy_mem.mp hi).1
  have hh := sum_le_card_nsmul _ _ _ he
  rw [smul_eq_mul,mul_one] at hh
  have hw : (wide H q z).Nonempty := by
    by_contra hs
    have hz (i) (hi : i ∈ busy H q z) : (dest H q z i).card = 0 := by
      obtain ⟨s,ht⟩ := e.origin.nonempty i
      exact card_eq_zero.mpr (eq_empty_of_forall_notMem (fun j hj =>
        hs ⟨j,(e.origin.dest_info ht hj).2.2⟩))
    rw [sum_eq_zero hz] at h
    have := e.minimum.1
    have := wide_card H q z
    omega
  have := card_pos.mpr hw
  have := wide_card H q z
  have := e.minimum.1
  have := e.outside
  refine ⟨by omega,by omega,?_⟩
  intro i hi
  by_contra hn
  have hq := sum_lt_sum he ⟨i,hi,by have := not_lt.mp (mt card_pos.mp hn); omega⟩
  rw [sum_const,smul_eq_mul,mul_one] at hq
  omega



private lemma Corner.pair_busy (e : Corner H q z) (hi : i ∈ busy H q z) :
    ∃ s, sites H q z i = {s} ∧
      ((busy H q z).filter fun j => sites H q z j = {s}).card = 2 := by
  obtain ⟨hw,_,ha⟩ := e.range_busy
  obtain ⟨j,hj⟩ := ha _ hi
  obtain ⟨hsolo,hsub⟩ := busy_mem.mp hi
  obtain ⟨_,s,hs⟩ := solo_mem.mp hsolo
  refine ⟨s,hs,?_⟩
  have hsi : s ∈ sites H q z i := by rw [hs]; simp
  obtain ⟨h₁,h₂,h₃⟩ := e.origin.dest_info hsi hj
  have ht := (mem_erase.mp h₁).2
  have hn := site_ne hsi
  have hu (x) (hx : x ∈ (sites Hᵀ z q s).erase j) : x ∈ solo H q z ∧ sites H q z x = {s} := by
    obtain ⟨hne,hx⟩ := mem_erase.mp hx
    have hz := site_ne hx
    have hy : x ∈ solo H q z := by
      by_contra h
      exact hne (card_le_one.mp hw.le _ (wide_mem.mpr ⟨hz,h⟩) j h₃)
    exact ⟨hy,solo_site hy ((e.origin.dual hn hz).mp hx)⟩
  have he : (busy H q z).filter (fun x => sites H q z x = {s}) =
      (sites Hᵀ z q s).erase j := by
    ext x
    rw [mem_filter]
    constructor
    · rintro ⟨hx,hxs⟩
      have h' := (busy_mem.mp hx).1
      refine mem_erase.mpr ⟨?_,(e.origin.dual hn (solo_mem.mp h').1).mpr (by rw [hxs]; simp)⟩
      rintro rfl
      exact (wide_mem.mp h₃).2 h'
    intro hx
    obtain ⟨hv,he⟩ := hu x hx
    exact ⟨busy_mem.mpr ⟨hv,by rw [he,← hs]; exact hsub⟩,he⟩
  rw [he]
  have hv := sum_erase_add (sites Hᵀ z q s) (fun x => T H q z x s) ht
  have hf (x) (hx : x ∈ (sites Hᵀ z q s).erase j) : T H q z x s = -1 :=
    e.origin.one (solo_mem.mp (hu _ hx).1).1 (hu _ hx).2
  rw [sum_eq_card_nsmul hf,nsmul_eq_mul,h₂,e.origin.sum_col hn] at hv
  have hb : ((sites Hᵀ z q s).erase j).card ≤ 3 := by
    rw [card_erase_of_mem ht]
    have := e.origin.transp.size hn
    omega
  generalize ((sites Hᵀ z q s).erase j).card = n at hv hb ⊢
  interval_cases n
  · rw [Nat.cast_zero] at hv
    exfalso
    apply ne_two_k7
    linear_combination hv
  · rw [Nat.cast_one] at hv
    exfalso
    apply one_ne_zero (α:=k7)
    linear_combination hv
  · rfl
  rw [Nat.cast_ofNat] at hv
  exfalso
  apply one_ne_zero (α:=k7)
  linear_combination -hv

private lemma Corner.impossible (e : Corner H q z) : False := by
  obtain ⟨_,hc,_⟩ := e.range_busy
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (busy H q z).card by omega)
  obtain ⟨s,_,hs⟩ := e.pair_busy hi
  let F := fun u => (busy H q z).filter fun x => sites H q z x = {u}
  have h : ¬busy H q z ⊆ F s := fun h => by
    have := card_le_card h
    unfold F at this
    omega
  obtain ⟨j,hj,hn⟩ := not_subset.mp h
  obtain ⟨t,ht,ht'⟩ := e.pair_busy hj
  have hd : Disjoint (F s) (F t) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact hn (mem_filter.mpr ⟨hj,ht.trans ((mem_filter.mp hy).2.symm.trans (mem_filter.mp hx).2)⟩)
  have hh := card_le_card (show F s ∪ F t ⊆ busy H q z from union_subset (filter_subset _ _) (filter_subset _ _))
  rw [card_union_of_disjoint hd,hc] at hh
  unfold F at hh
  omega


end Seven

end DoubleLayers

section Boundary

open Finset

local notation "R₇" => ↥𝓞_ℂ_[7]
local notation "π₇" => IsLocalRing.residue 𝓞_ℂ_[7]
private abbrev Sq7 (R : Type) := Fin 7 → Fin 7 → R

/-- Extract a common factor from a family of integral elements, not all zero, so that at least one
of the quotients is a unit. -/
private lemma extract_unit {I : Type} [Fintype I] (v : I → R₇) (hv : ∃ i, v i ≠ 0) :
    ∃ (m : R₇) (w : I → R₇), m ≠ 0 ∧ (∀ i, v i = m * w i) ∧ ∃ i, π₇ (w i) ≠ 0 := by
  obtain ⟨i,hi⟩ := hv
  obtain ⟨j,-,hj⟩ := exists_max_image univ (fun k => ‖(v k : ℂ_[7])‖) ⟨i,mem_univ i⟩
  have hn : (v j : ℂ_[7]) ≠ 0 := by
    apply norm_pos_iff.mp
    exact lt_of_lt_of_le (norm_pos_iff.mpr (fun e => hi (Subtype.ext e))) (hj i (mem_univ i))
  let w (k : I) : R₇ := ⟨(v k : ℂ_[7]) / (v j : ℂ_[7]), by
    rw [mem_integers_iff, norm_div]
    exact div_le_one_of_le₀ (hj k (mem_univ k)) (norm_nonneg _)⟩
  refine ⟨v j,w,fun e => hn (by rw [e]; rfl),fun k => ?_,j,?_⟩
  · apply Subtype.ext
    change (v k : ℂ_[7]) = (v j : ℂ_[7]) * ((v k : ℂ_[7]) / (v j : ℂ_[7]))
    rw [mul_div_cancel₀ _ hn]
  · have h : w j = 1 := Subtype.ext (div_self hn)
    rw [h, map_one]
    exact one_ne_zero

private def based7 {R : Type} [Zero R] (U : Sq7 R) : Prop :=
  (∀ i, U 0 i = 0) ∧ (∀ i, U i 0 = 0) ∧ U 3 3 = 0

private def edgeEq (P U V : Sq7 R₇) : Prop :=
  ∀ i k, i ≠ k → ∀ (a : Fin 7 → R₇) (c : R₇),
    (∀ j, a j * P k j = c * P i j) → ∑ j, a j * (1 + U i j) * V k j = 0

private def boundaryEq (P Z : Sq7 R₇) (W : Sq7 k7) (T : k7) : Prop :=
  ∀ i k, i ≠ k → ∀ (a : Fin 7 → R₇) (c : R₇),
    (∀ j, a j * P k j = c * P i j) →
    (∑ j, a j) = 0 → (∑ j, a j * (Z i j - Z k j)) = 0 →
      ∑ j, π₇ (a j) * (W i j - W k j - T * (π₇ (Z i j) - π₇ (Z k j)) * π₇ (Z k j)) = 0

private lemma boundary_eq {P U V Z Y : Sq7 R₇} {m s T : R₇}
    (hm : m ≠ 0) (hs : π₇ s = 0) (hsq : s^2 = m*T)
    (he : ∀ i j, U i j = s*Z i j + m*Y i j)
    (hi : ∀ i j, (1 + U i j) * V i j = 1) (hv : ∀ i j, π₇ (V i j) = 1)
    (hg : edgeEq P U V) :
    boundaryEq P Z (fun i j => π₇ (Y i j)) (π₇ T) := by
  intro i k hik a c ha h0 hd
  have hx : ∑ j, a j * (Y i j - Y k j - s * (Z i j - Z k j) * Y k j -
      T * (Z i j - Z k j) * Z k j) * V k j = 0 := by
    apply mul_left_cancel₀ hm
    rw [mul_zero, ← sub_self (0 : R₇)]
    calc
      _ = (∑ j, a j * (1 + U i j) * V k j) -
          ((∑ j, a j) + s * ∑ j, a j * (Z i j - Z k j)) := by
        rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
        apply sum_congr rfl
        intro j _
        have h := hi k j
        rw [he] at h
        rw [he]
        linear_combination -a j * (1 + s * (Z i j - Z k j)) * h +
          a j * (Z i j - Z k j) * Z k j * V k j * hsq
      _ = _ := by rw [hg i k hik a c ha, h0, hd, mul_zero, add_zero]
  simpa only [map_sum, map_sub, map_mul, hs, hv, zero_mul, sub_zero, mul_one, map_zero]
    using congrArg π₇ hx


/-- If the first-order kernel is spanned by Z and the second-order term along Z is not in the
residual image, there is no nontrivial lift. -/
private lemma boundary_rigid {P Z U V : Sq7 R₇} (hb : based7 U) (hz : based7 Z)
    (hu : ∀ i j, π₇ (U i j) = 0) (hi : ∀ i j, (1 + U i j) * V i j = 1)
    (hg : edgeEq P U V) (hg' : edgeEq (flip P) (flip U) (flip V))
    (p q : Fin 7) (hzp : π₇ (Z p q) ≠ 0)
    (hker : ∀ (W : Sq7 k7) (T : k7), based7 W → W p q = 0 →
      boundaryEq P Z W T → boundaryEq (flip P) (flip Z) (flip W) T →
      T = 0 ∧ ∀ i j, W i j = 0) :
    ∀ i j, U i j = 0 := by
  obtain ⟨s,hs⟩ := ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp hzp).dvd (a := U p q)
  rw [mul_comm] at hs
  have hs0 : π₇ s = 0 := by
    have h := hu p q
    rw [hs, map_mul] at h
    exact (mul_eq_zero.mp h).resolve_right hzp
  have hv (i j) : π₇ (V i j) = 1 := by
    simpa only [map_mul, map_add, map_one, hu, add_zero, one_mul] using congrArg π₇ (hi i j)
  let v : Option (Fin 7 × Fin 7) → R₇
    | none => s^2
    | some (i,j) => U i j - s*Z i j
  by_cases hall : ∀ i, v i = 0
  · have hs' : s = 0 := by simpa [v] using hall none
    intro i j
    simpa [v, hs'] using hall (some (i,j))
  push Not at hall
  obtain ⟨m,w,hm,hw,hw'⟩ := extract_unit v hall
  let Y (i j : Fin 7) := w (some (i,j))
  let W (i j : Fin 7) := π₇ (Y i j)
  have he (i j) : U i j = s*Z i j + m*Y i j :=
    (sub_eq_iff_eq_add'.mp (hw (some (i,j))))
  have hz0 (i j) (h : U i j = s*Z i j) : W i j = 0 := by
    have hy : m*Y i j = 0 := by rw [← show U i j - s*Z i j = m*Y i j from hw (some (i,j)), h, sub_self]
    exact (congrArg π₇ ((mul_eq_zero.mp hy).resolve_left hm)).trans (map_zero _)
  have hbw : based7 W :=
    ⟨fun i => hz0 _ _ (by rw [hb.1, hz.1, mul_zero]),
     fun i => hz0 _ _ (by rw [hb.2.1, hz.2.1, mul_zero]),
     hz0 _ _ (by rw [hb.2.2, hz.2.2, mul_zero])⟩
  have hsq : s^2 = m * w none := hw none
  obtain ⟨ht,hW⟩ := hker W _ hbw (hz0 p q hs)
    (boundary_eq hm hs0 hsq he hi hv hg)
    (boundary_eq (Z := flip Z) (Y := flip Y) hm hs0 hsq (fun i j => he j i)
      (fun i j => hi j i) (fun i j => hv j i) hg')
  obtain ⟨(_|⟨i,j⟩),hn⟩ := hw'
  · exact (hn ht).elim
  · exact (hn (hW i j)).elim


/-- The Petrescu table multiplied by u to clear the entrywise denominators. -/
private noncomputable def cleared (r u : R₇) : Sq7 R₇ :=
  ![![-u, r*u, u, r*u, r*u, u, u],
    ![r*u, -r*u, r^2*u, r^2*u, r^2*u, u, u],
    ![u, r^2*u, -r^2*u, u, u, u, u],
    ![r*u, r^2*u, u, u^2, -u^2, r^2*u, r*u],
    ![r*u, r^2*u, u, -u^2, u^2, r*u, r^2*u],
    ![u, u, u, r^2*u, r*u, 1, -1],
    ![u, u, u, r*u, r^2*u, -1, 1]]

/-- Take t = -r² u. Remove the row and column potentials from the K of
`notes/three-classes-lift.md` and subtract the pattern direction, so that the first row, the first
column and the (3,3) entry vanish. Below only its exact linear identity in the chosen quotient
expressions is needed. -/
private noncomputable def tangent (r u : R₇) : Sq7 R₇ :=
  ![![0, 0, 0, 0, 0, 0, 0],
    ![0, 2 - 2*u^2 - 2*r + 2*r*u^2, -2 - 4*u^2 - 4*r - 2*r*u^2, -1 - 2*u^2 - 2*r - r*u^2, -1 - 2*u^2 - 2*r - r*u^2, -3*u^2 - 3*r, -3*u^2 - 3*r],
    ![0, -2 - 4*u^2 - 4*r - 2*r*u^2, -4 - 2*u^2 - 2*r - 4*r*u^2, -3 - 3*u^2 - 3*r - 3*r*u^2, -3 - 3*u^2 - 3*r - 3*r*u^2, -1 - 2*u^2 - 2*r - r*u^2, -1 - 2*u^2 - 2*r - r*u^2],
    ![0, -1 - 2*u^2 - 2*r - r*u^2, -3 - 3*u^2 - 3*r - 3*r*u^2, 0, 3*u + 3*r*u, -1 - 2*u^2 - 2*r - r*u^2, -1 - 2*u^2 - 2*r - r*u^2],
    ![0, -1 - 2*u^2 - 2*r - r*u^2, -3 - 3*u^2 - 3*r - 3*r*u^2, 3*u + 3*r*u, 0, -1 - 2*u^2 - 2*r - r*u^2, -1 - 2*u^2 - 2*r - r*u^2],
    ![0, -3*u^2 - 3*r, -1 - 2*u^2 - 2*r - r*u^2, -1 - 2*u^2 - 2*r - r*u^2, -1 - 2*u^2 - 2*r - r*u^2, -2 - 4*u^2 - 4*r - 2*r*u^2, -2 - 3*u - 4*u^2 - 4*r - 3*r*u - 2*r*u^2],
    ![0, -3*u^2 - 3*r, -1 - 2*u^2 - 2*r - r*u^2, -1 - 2*u^2 - 2*r - r*u^2, -1 - 2*u^2 - 2*r - r*u^2, -2 - 3*u - 4*u^2 - 4*r - 3*r*u - 2*r*u^2, -2 - 4*u^2 - 4*r - 2*r*u^2]]

private lemma sum_fin7 {A : Type} [AddCommMonoid A] (f : Fin 7 → A) :
    ∑ j, f j = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  rw [show (univ : Finset (Fin 7)) = {0,1,2,3,4,5,6} by decide]
  simp [add_assoc]

variable {r u : R₇} {W : Sq7 k7} {T : k7}

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 600000 in
private lemma test03 (hr : r^2 + r + 1 = 0) (hr4 : π₇ r = 4) (hu : π₇ u = 0)
    (hb : based7 W) (_hp : W 1 1 = 0) (hg : boundaryEq (cleared r u) (tangent r u) W T) :
    4*W 3 4 = 0 := by
  have e := hg 0 3 (by decide) ![-r^2*u, r^2*u, u, r, -r, r*u, r^2*u] u
    (by
      intro j
      fin_cases j <;> simp only [cleared, Matrix.cons_val, Fin.zero_eta, Fin.reduceFinMk] <;> grind only)
    (by simp only [sum_fin7, Matrix.cons_val]; linear_combination (u) * hr)
    (by simp only [sum_fin7, tangent, Matrix.cons_val]; linear_combination (3*u + 3*u^3 + 4*r*u + 2*r*u^3) * hr)
  simp only [sum_fin7, tangent, Matrix.cons_val, map_add, map_sub, map_mul, map_neg,
    map_pow, map_one, map_zero, map_ofNat, hr4, hu, hb.1, hb.2.1, hb.2.2, _hp] at e
  grind only

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 600000 in
private lemma test04 (hr : r^2 + r + 1 = 0) (hr4 : π₇ r = 4) (hu : π₇ u = 0)
    (hb : based7 W) (_hp : W 1 1 = 0) (hg : boundaryEq (cleared r u) (tangent r u) W T) :
    4*W 4 3 + 3*W 4 4 = 0 := by
  have e := hg 0 4 (by decide) ![-r^2*u, r^2*u, u, -r, r, r^2*u, r*u] u
    (by
      intro j
      fin_cases j <;> simp only [cleared, Matrix.cons_val, Fin.zero_eta, Fin.reduceFinMk] <;> grind only)
    (by simp only [sum_fin7, Matrix.cons_val]; linear_combination (u) * hr)
    (by simp only [sum_fin7, tangent, Matrix.cons_val]; linear_combination (3*u + 3*u^3 + 4*r*u + 2*r*u^3) * hr)
  simp only [sum_fin7, tangent, Matrix.cons_val, map_add, map_sub, map_mul, map_neg,
    map_pow, map_one, map_zero, map_ofNat, hr4, hu, hb.1, hb.2.1, hb.2.2, _hp] at e
  grind only

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 600000 in
private lemma test50 (hr : r^2 + r + 1 = 0) (hr4 : π₇ r = 4) (hu : π₇ u = 0)
    (hb : based7 W) (_hp : W 1 1 = 0) (hg : boundaryEq (cleared r u) (tangent r u) W T) :
    W 5 5 + 6*W 5 6 = 0 := by
  have e := hg 5 0 (by decide) ![-u, r^2*u, u, r*u, u, 1, -1] u
    (by
      intro j
      fin_cases j <;> simp only [cleared, Matrix.cons_val, Fin.zero_eta, Fin.reduceFinMk] <;> grind only)
    (by simp only [sum_fin7, Matrix.cons_val]; linear_combination (u) * hr)
    (by simp only [sum_fin7, tangent, Matrix.cons_val]; linear_combination (u - 4*u^3 - 3*r*u) * hr)
  simp only [sum_fin7, tangent, Matrix.cons_val, map_add, map_sub, map_mul, map_neg,
    map_pow, map_one, map_zero, map_ofNat, hr4, hu, hb.1, hb.2.1, hb.2.2, _hp] at e
  grind only

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 600000 in
private lemma test60 (hr : r^2 + r + 1 = 0) (hr4 : π₇ r = 4) (hu : π₇ u = 0)
    (hb : based7 W) (_hp : W 1 1 = 0) (hg : boundaryEq (cleared r u) (tangent r u) W T) :
    6*W 6 5 + W 6 6 = 0 := by
  have e := hg 6 0 (by decide) ![-u, r^2*u, u, u, r*u, -1, 1] u
    (by
      intro j
      fin_cases j <;> simp only [cleared, Matrix.cons_val, Fin.zero_eta, Fin.reduceFinMk] <;> grind only)
    (by simp only [sum_fin7, Matrix.cons_val]; linear_combination (u) * hr)
    (by simp only [sum_fin7, tangent, Matrix.cons_val]; linear_combination (u - 4*u^3 - 3*r*u) * hr)
  simp only [sum_fin7, tangent, Matrix.cons_val, map_add, map_sub, map_mul, map_neg,
    map_pow, map_one, map_zero, map_ofNat, hr4, hu, hb.1, hb.2.1, hb.2.2, _hp] at e
  grind only

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 600000 in
private lemma test13 (hr : r^2 + r + 1 = 0) (hr4 : π₇ r = 4) (hu : π₇ u = 0)
    (hb : based7 W) (_hp : W 1 1 = 0) (hg : boundaryEq (cleared r u) (tangent r u) W T) :
    2*W 1 3 + 5*W 1 4 + 2*W 3 4 = 0 := by
  have e := hg 1 3 (by decide) ![u, -r^2*u, r^2*u, r^2, -r^2, r*u, r^2*u] u
    (by
      intro j
      fin_cases j <;> simp only [cleared, Matrix.cons_val, Fin.zero_eta, Fin.reduceFinMk] <;> grind only)
    (by simp only [sum_fin7, Matrix.cons_val]; linear_combination (u) * hr)
    (by simp only [sum_fin7, tangent, Matrix.cons_val]; linear_combination (r*u - r*u^3) * hr)
  simp only [sum_fin7, tangent, Matrix.cons_val, map_add, map_sub, map_mul, map_neg,
    map_pow, map_one, map_zero, map_ofNat, hr4, hu, hb.1, hb.2.1, hb.2.2, _hp] at e
  grind only

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 600000 in
private lemma test23 (hr : r^2 + r + 1 = 0) (hr4 : π₇ r = 4) (hu : π₇ u = 0)
    (hb : based7 W) (_hp : W 1 1 = 0) (hg : boundaryEq (cleared r u) (tangent r u) W T) :
    W 2 3 + 6*W 2 4 + W 3 4 = 0 := by
  have e := hg 2 3 (by decide) ![r^2*u, u, -r^2*u, 1, -1, r*u, r^2*u] u
    (by
      intro j
      fin_cases j <;> simp only [cleared, Matrix.cons_val, Fin.zero_eta, Fin.reduceFinMk] <;> grind only)
    (by simp only [sum_fin7, Matrix.cons_val]; linear_combination (u) * hr)
    (by simp only [sum_fin7, tangent, Matrix.cons_val]; linear_combination (2*u - 2*u^3 - r*u + r*u^3) * hr)
  simp only [sum_fin7, tangent, Matrix.cons_val, map_add, map_sub, map_mul, map_neg,
    map_pow, map_one, map_zero, map_ofNat, hr4, hu, hb.1, hb.2.1, hb.2.2, _hp] at e
  grind only

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 600000 in
private lemma test51 (hr : r^2 + r + 1 = 0) (hr4 : π₇ r = 4) (hu : π₇ u = 0)
    (hb : based7 W) (_hp : W 1 1 = 0) (hg : boundaryEq (cleared r u) (tangent r u) W T) :
    6*W 1 5 + W 1 6 + W 5 5 + 6*W 5 6 = 0 := by
  have e := hg 5 1 (by decide) ![r^2*u, -r^2*u, r*u, u, r^2*u, 1, -1] u
    (by
      intro j
      fin_cases j <;> simp only [cleared, Matrix.cons_val, Fin.zero_eta, Fin.reduceFinMk] <;> grind only)
    (by simp only [sum_fin7, Matrix.cons_val]; linear_combination (u) * hr)
    (by simp only [sum_fin7, tangent, Matrix.cons_val]; linear_combination (3*u + r*u + 2*r*u^3) * hr)
  simp only [sum_fin7, tangent, Matrix.cons_val, map_add, map_sub, map_mul, map_neg,
    map_pow, map_one, map_zero, map_ofNat, hr4, hu, hb.1, hb.2.1, hb.2.2, _hp] at e
  grind only

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 600000 in
private lemma test52 (hr : r^2 + r + 1 = 0) (hr4 : π₇ r = 4) (hu : π₇ u = 0)
    (hb : based7 W) (_hp : W 1 1 = 0) (hg : boundaryEq (cleared r u) (tangent r u) W T) :
    6*W 2 5 + W 2 6 + W 5 5 + 6*W 5 6 = 0 := by
  have e := hg 5 2 (by decide) ![u, r*u, -r*u, r^2*u, r*u, 1, -1] u
    (by
      intro j
      fin_cases j <;> simp only [cleared, Matrix.cons_val, Fin.zero_eta, Fin.reduceFinMk] <;> grind only)
    (by simp only [sum_fin7, Matrix.cons_val]; linear_combination (u) * hr)
    (by simp only [sum_fin7, tangent, Matrix.cons_val]; linear_combination (3*u + r*u + 2*r*u^3) * hr)
  simp only [sum_fin7, tangent, Matrix.cons_val, map_add, map_sub, map_mul, map_neg,
    map_pow, map_one, map_zero, map_ofNat, hr4, hu, hb.1, hb.2.1, hb.2.2, _hp] at e
  grind only

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 600000 in
private lemma test35 (hr : r^2 + r + 1 = 0) (hr4 : π₇ r = 4) (hu : π₇ u = 0)
    (hb : based7 W) (_hp : W 1 1 = 0) (hg : boundaryEq (cleared r u) (tangent r u) W T) :
    2*W 3 1 + W 3 2 + 5*W 5 1 + 6*W 5 2 + 4*T = 0 := by
  have e := hg 3 5 (by decide) ![r, r^2, 1, r*u, -r^2*u, r^2*u, -r*u] 1
    (by
      intro j
      fin_cases j <;> simp only [cleared, Matrix.cons_val, Fin.zero_eta, Fin.reduceFinMk] <;> grind only)
    (by simp only [sum_fin7, Matrix.cons_val]; linear_combination hr)
    (by simp only [sum_fin7, tangent, Matrix.cons_val]; linear_combination (-2 - u^2 + r - 4*r*u^2) * hr)
  simp only [sum_fin7, tangent, Matrix.cons_val, map_add, map_sub, map_mul, map_neg,
    map_pow, map_one, map_zero, map_ofNat, hr4, hu, hb.1, hb.2.1, hb.2.2, _hp] at e
  grind only

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 600000 in
private lemma test53 (hr : r^2 + r + 1 = 0) (hr4 : π₇ r = 4) (hu : π₇ u = 0)
    (hb : based7 W) (_hp : W 1 1 = 0) (hg : boundaryEq (cleared r u) (tangent r u) W T) :
    4*W 3 4 + 3*W 3 5 + 2*W 3 6 + 2*W 5 3 + 3*W 5 4 + 4*W 5 5 + 5*W 5 6 + 6*T = 0 := by
  have e := hg 5 3 (by decide) ![r^2*u, r*u, u, r^2, -r, r, -r^2] u
    (by
      intro j
      fin_cases j <;> simp only [cleared, Matrix.cons_val, Fin.zero_eta, Fin.reduceFinMk] <;> grind only)
    (by simp only [sum_fin7, Matrix.cons_val]; linear_combination (u) * hr)
    (by simp only [sum_fin7, tangent, Matrix.cons_val]; linear_combination (2*u + u^3 + 3*r*u) * hr)
  simp only [sum_fin7, tangent, Matrix.cons_val, map_add, map_sub, map_mul, map_neg,
    map_pow, map_one, map_zero, map_ofNat, hr4, hu, hb.1, hb.2.1, hb.2.2, _hp] at e
  grind only

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 600000 in
private lemma test54 (hr : r^2 + r + 1 = 0) (hr4 : π₇ r = 4) (hu : π₇ u = 0)
    (hb : based7 W) (_hp : W 1 1 = 0) (hg : boundaryEq (cleared r u) (tangent r u) W T) :
    2*W 4 3 + 3*W 4 4 + 5*W 4 5 + 4*W 4 6 + 5*W 5 3 + 4*W 5 4 + 2*W 5 5 + 3*W 5 6 + T = 0 := by
  have e := hg 5 4 (by decide) ![r^2*u, r*u, u, -r^2, r, r^2, -r] u
    (by
      intro j
      fin_cases j <;> simp only [cleared, Matrix.cons_val, Fin.zero_eta, Fin.reduceFinMk] <;> grind only)
    (by simp only [sum_fin7, Matrix.cons_val]; linear_combination (u) * hr)
    (by simp only [sum_fin7, tangent, Matrix.cons_val]; linear_combination (2*u + u^3 + 3*r*u) * hr)
  simp only [sum_fin7, tangent, Matrix.cons_val, map_add, map_sub, map_mul, map_neg,
    map_pow, map_one, map_zero, map_ofNat, hr4, hu, hb.1, hb.2.1, hb.2.2, _hp] at e
  grind only

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 600000 in
private lemma test63 (hr : r^2 + r + 1 = 0) (hr4 : π₇ r = 4) (hu : π₇ u = 0)
    (hb : based7 W) (_hp : W 1 1 = 0) (hg : boundaryEq (cleared r u) (tangent r u) W T) :
    2*W 3 4 + 4*W 3 5 + 5*W 3 6 + 4*W 6 3 + 5*W 6 4 + 3*W 6 5 + 2*W 6 6 + T = 0 := by
  have e := hg 6 3 (by decide) ![r^2*u, r*u, u, r, -r^2, -r, r^2] u
    (by
      intro j
      fin_cases j <;> simp only [cleared, Matrix.cons_val, Fin.zero_eta, Fin.reduceFinMk] <;> grind only)
    (by simp only [sum_fin7, Matrix.cons_val]; linear_combination (u) * hr)
    (by simp only [sum_fin7, tangent, Matrix.cons_val]; linear_combination (2*u + u^3 + 3*r*u) * hr)
  simp only [sum_fin7, tangent, Matrix.cons_val, map_add, map_sub, map_mul, map_neg,
    map_pow, map_one, map_zero, map_ofNat, hr4, hu, hb.1, hb.2.1, hb.2.2, _hp] at e
  grind only

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 600000 in
private lemma test05 (hr : r^2 + r + 1 = 0) (hr4 : π₇ r = 4) (hu : π₇ u = 0)
    (hb : based7 W) (_hp : W 1 1 = 0) (hg : boundaryEq (cleared r u) (tangent r u) W T) :
    3*W 5 1 + 6*W 5 2 + 5*W 5 3 + 6*W 5 4 + 4*T = 0 := by
  have e := hg 0 5 (by decide) ![-1, r, 1, r^2, 1, u, -u] 1
    (by
      intro j
      fin_cases j <;> simp only [cleared, Matrix.cons_val, Fin.zero_eta, Fin.reduceFinMk] <;> grind only)
    (by simp only [sum_fin7, Matrix.cons_val]; linear_combination hr)
    (by simp only [sum_fin7, tangent, Matrix.cons_val]; linear_combination (2 + u^2 + 2*r + r*u^2) * hr)
  simp only [sum_fin7, tangent, Matrix.cons_val, map_add, map_sub, map_mul, map_neg,
    map_pow, map_one, map_zero, map_ofNat, hr4, hu, hb.1, hb.2.1, hb.2.2, _hp] at e
  grind only

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 600000 in
private lemma test30 (hr : r^2 + r + 1 = 0) (hr4 : π₇ r = 4) (hu : π₇ u = 0)
    (hb : based7 W) (_hp : W 1 1 = 0) (hg : boundaryEq (cleared r u) (tangent r u) W T) :
    4*W 3 1 + W 3 2 + 2*W 3 5 + 4*W 3 6 = 0 := by
  have e := hg 3 0 (by decide) ![-r, r, 1, r^2*u, -r^2*u, r^2, r] 1
    (by
      intro j
      fin_cases j <;> simp only [cleared, Matrix.cons_val, Fin.zero_eta, Fin.reduceFinMk] <;> grind only)
    (by simp only [sum_fin7, Matrix.cons_val]; linear_combination hr)
    (by simp only [sum_fin7, tangent, Matrix.cons_val]; linear_combination (-3 - 3*u^2 - 2*r - 4*r*u^2) * hr)
  simp only [sum_fin7, tangent, Matrix.cons_val, map_add, map_sub, map_mul, map_neg,
    map_pow, map_one, map_zero, map_ofNat, hr4, hu, hb.1, hb.2.1, hb.2.2, _hp] at e
  grind only

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 600000 in
private lemma test15 (hr : r^2 + r + 1 = 0) (hr4 : π₇ r = 4) (hu : π₇ u = 0)
    (hb : based7 W) (_hp : W 1 1 = 0) (hg : boundaryEq (cleared r u) (tangent r u) W T) :
    2*W 1 2 + W 1 3 + 4*W 1 4 + 4*W 5 1 + 5*W 5 2 + 6*W 5 3 + 3*W 5 4 + 5*T = 0 := by
  have e := hg 1 5 (by decide) ![r, -r, r^2, 1, r, u, -u] 1
    (by
      intro j
      fin_cases j <;> simp only [cleared, Matrix.cons_val, Fin.zero_eta, Fin.reduceFinMk] <;> grind only)
    (by simp only [sum_fin7, Matrix.cons_val]; linear_combination hr)
    (by simp only [sum_fin7, tangent, Matrix.cons_val]; linear_combination (-3*u^2 - 2*r - r*u^2) * hr)
  simp only [sum_fin7, tangent, Matrix.cons_val, map_add, map_sub, map_mul, map_neg,
    map_pow, map_one, map_zero, map_ofNat, hr4, hu, hb.1, hb.2.1, hb.2.2, _hp] at e
  grind only

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 600000 in
private lemma test25 (hr : r^2 + r + 1 = 0) (hr4 : π₇ r = 4) (hu : π₇ u = 0)
    (hb : based7 W) (_hp : W 1 1 = 0) (hg : boundaryEq (cleared r u) (tangent r u) W T) :
    2*W 2 1 + 5*W 2 2 + 4*W 2 3 + 2*W 2 4 + 5*W 5 1 + 2*W 5 2 + 3*W 5 3 + 5*W 5 4 + 6*T = 0 := by
  have e := hg 2 5 (by decide) ![1, r^2, -r^2, r, r^2, u, -u] 1
    (by
      intro j
      fin_cases j <;> simp only [cleared, Matrix.cons_val, Fin.zero_eta, Fin.reduceFinMk] <;> grind only)
    (by simp only [sum_fin7, Matrix.cons_val]; linear_combination hr)
    (by simp only [sum_fin7, tangent, Matrix.cons_val]; linear_combination (-3*u^2 - 2*r - r*u^2) * hr)
  simp only [sum_fin7, tangent, Matrix.cons_val, map_add, map_sub, map_mul, map_neg,
    map_pow, map_one, map_zero, map_ofNat, hr4, hu, hb.1, hb.2.1, hb.2.2, _hp] at e
  grind only

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 600000 in
private lemma test31 (hr : r^2 + r + 1 = 0) (hr4 : π₇ r = 4) (hu : π₇ u = 0)
    (hb : based7 W) (_hp : W 1 1 = 0) (hg : boundaryEq (cleared r u) (tangent r u) W T) :
    3*W 1 2 + 5*W 1 5 + 3*W 1 6 + 3*W 3 1 + 4*W 3 2 + 2*W 3 5 + 4*W 3 6 = 0 := by
  have e := hg 3 1 (by decide) ![1, -r, r, r*u, -r*u, r^2, r] 1
    (by
      intro j
      fin_cases j <;> simp only [cleared, Matrix.cons_val, Fin.zero_eta, Fin.reduceFinMk] <;> grind only)
    (by simp only [sum_fin7, Matrix.cons_val]; linear_combination hr)
    (by simp only [sum_fin7, tangent, Matrix.cons_val]; linear_combination (r - r*u^2) * hr)
  simp only [sum_fin7, tangent, Matrix.cons_val, map_add, map_sub, map_mul, map_neg,
    map_pow, map_one, map_zero, map_ofNat, hr4, hu, hb.1, hb.2.1, hb.2.2, _hp] at e
  grind only

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 600000 in
private lemma test32 (hr : r^2 + r + 1 = 0) (hr4 : π₇ r = 4) (hu : π₇ u = 0)
    (hb : based7 W) (_hp : W 1 1 = 0) (hg : boundaryEq (cleared r u) (tangent r u) W T) :
    6*W 2 1 + 4*W 2 2 + 5*W 2 5 + 3*W 2 6 + W 3 1 + 3*W 3 2 + 2*W 3 5 + 4*W 3 6 + 5*T = 0 := by
  have e := hg 3 2 (by decide) ![r, 1, -r, u, -u, r^2, r] 1
    (by
      intro j
      fin_cases j <;> simp only [cleared, Matrix.cons_val, Fin.zero_eta, Fin.reduceFinMk] <;> grind only)
    (by simp only [sum_fin7, Matrix.cons_val]; linear_combination hr)
    (by simp only [sum_fin7, tangent, Matrix.cons_val]; linear_combination (1 - u^2) * hr)
  simp only [sum_fin7, tangent, Matrix.cons_val, map_add, map_sub, map_mul, map_neg,
    map_pow, map_one, map_zero, map_ofNat, hr4, hu, hb.1, hb.2.1, hb.2.2, _hp] at e
  grind only

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 600000 in
private lemma test01 (hr : r^2 + r + 1 = 0) (hr4 : π₇ r = 4) (hu : π₇ u = 0)
    (hb : based7 W) (_hp : W 1 1 = 0) (hg : boundaryEq (cleared r u) (tangent r u) W T) :
    3*W 1 2 + 5*W 1 3 + 5*W 1 4 + 6*W 1 5 + 6*W 1 6 + 3*T = 0 := by
  have e := hg 0 1 (by decide) ![-r^2, -1, r, r^2, r^2, 1, 1] 1
    (by
      intro j
      fin_cases j <;> simp only [cleared, Matrix.cons_val, Fin.zero_eta, Fin.reduceFinMk] <;> grind only)
    (by simp only [sum_fin7, Matrix.cons_val]; linear_combination hr)
    (by simp only [sum_fin7, tangent, Matrix.cons_val]; linear_combination (2 + 4*u^2 + 4*r + 2*r*u^2) * hr)
  simp only [sum_fin7, tangent, Matrix.cons_val, map_add, map_sub, map_mul, map_neg,
    map_pow, map_one, map_zero, map_ofNat, hr4, hu, hb.1, hb.2.1, hb.2.2, _hp] at e
  grind only

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 600000 in
private lemma test02 (hr : r^2 + r + 1 = 0) (hr4 : π₇ r = 4) (hu : π₇ u = 0)
    (hb : based7 W) (_hp : W 1 1 = 0) (hg : boundaryEq (cleared r u) (tangent r u) W T) :
    5*W 2 1 + 4*W 2 2 + 3*W 2 3 + 3*W 2 4 + 6*W 2 5 + 6*W 2 6 + 4*T = 0 := by
  have e := hg 0 2 (by decide) ![-1, r^2, -r, r, r, 1, 1] 1
    (by
      intro j
      fin_cases j <;> simp only [cleared, Matrix.cons_val, Fin.zero_eta, Fin.reduceFinMk] <;> grind only)
    (by simp only [sum_fin7, Matrix.cons_val]; linear_combination hr)
    (by simp only [sum_fin7, tangent, Matrix.cons_val]; linear_combination (2 + 4*u^2 + 4*r + 2*r*u^2) * hr)
  simp only [sum_fin7, tangent, Matrix.cons_val, map_add, map_sub, map_mul, map_neg,
    map_pow, map_one, map_zero, map_ofNat, hr4, hu, hb.1, hb.2.1, hb.2.2, _hp] at e
  grind only

set_option maxHeartbeats 2500000 in
/-- 35 independent necessary linear relations, including the quadratic obstruction T. -/
private lemma boundary_kernel (hr : r^2 + r + 1 = 0) (hr4 : π₇ r = 4) (hu : π₇ u = 0)
    (hb : based7 W) (hp : W 1 1 = 0)
    (hg : boundaryEq (cleared r u) (tangent r u) W T)
    (hf : boundaryEq (flip (cleared r u)) (flip (tangent r u)) (flip W) T) :
    T = 0 ∧ ∀ i j, W i j = 0 := by
  have he : flip (cleared r u) = cleared r u := by
    funext i j
    fin_cases i <;> fin_cases j <;> rfl
  have he' : flip (tangent r u) = tangent r u := by
    funext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [he, he'] at hf
  have hb' : based7 (flip W) := ⟨hb.2.1,hb.1,hb.2.2⟩
  have h03 := test03 hr hr4 hu hb hp hg
  have h03' := test03 hr hr4 hu hb' hp hf
  have h04 := test04 hr hr4 hu hb hp hg
  have h50 := test50 hr hr4 hu hb hp hg
  have h50' := test50 hr hr4 hu hb' hp hf
  have h60 := test60 hr hr4 hu hb hp hg
  have h13 := test13 hr hr4 hu hb hp hg
  have h13' := test13 hr hr4 hu hb' hp hf
  have h23 := test23 hr hr4 hu hb hp hg
  have h23' := test23 hr hr4 hu hb' hp hf
  have h51 := test51 hr hr4 hu hb hp hg
  have h51' := test51 hr hr4 hu hb' hp hf
  have h52 := test52 hr hr4 hu hb hp hg
  have h52' := test52 hr hr4 hu hb' hp hf
  have h35 := test35 hr hr4 hu hb hp hg
  have h35' := test35 hr hr4 hu hb' hp hf
  have h53 := test53 hr hr4 hu hb hp hg
  have h53' := test53 hr hr4 hu hb' hp hf
  have h54 := test54 hr hr4 hu hb hp hg
  have h54' := test54 hr hr4 hu hb' hp hf
  have h63 := test63 hr hr4 hu hb hp hg
  have h63' := test63 hr hr4 hu hb' hp hf
  have h05 := test05 hr hr4 hu hb hp hg
  have h05' := test05 hr hr4 hu hb' hp hf
  have h30 := test30 hr hr4 hu hb hp hg
  have h30' := test30 hr hr4 hu hb' hp hf
  have h15 := test15 hr hr4 hu hb hp hg
  have h15' := test15 hr hr4 hu hb' hp hf
  have h25 := test25 hr hr4 hu hb hp hg
  have h31 := test31 hr hr4 hu hb hp hg
  have h31' := test31 hr hr4 hu hb' hp hf
  have h32 := test32 hr hr4 hu hb hp hg
  have h01 := test01 hr hr4 hu hb hp hg
  have h01' := test01 hr hr4 hu hb' hp hf
  have h02 := test02 hr hr4 hu hb hp hg
  have all : W 1 2 = 0 ∧
      W 1 3 = 0 ∧
      W 1 4 = 0 ∧
      W 1 5 = 0 ∧
      W 1 6 = 0 ∧
      W 2 1 = 0 ∧
      W 2 2 = 0 ∧
      W 2 3 = 0 ∧
      W 2 4 = 0 ∧
      W 2 5 = 0 ∧
      W 2 6 = 0 ∧
      W 3 1 = 0 ∧
      W 3 2 = 0 ∧
      W 3 4 = 0 ∧
      W 3 5 = 0 ∧
      W 3 6 = 0 ∧
      W 4 1 = 0 ∧
      W 4 2 = 0 ∧
      W 4 3 = 0 ∧
      W 4 4 = 0 ∧
      W 4 5 = 0 ∧
      W 4 6 = 0 ∧
      W 5 1 = 0 ∧
      W 5 2 = 0 ∧
      W 5 3 = 0 ∧
      W 5 4 = 0 ∧
      W 5 5 = 0 ∧
      W 5 6 = 0 ∧
      W 6 1 = 0 ∧
      W 6 2 = 0 ∧
      W 6 3 = 0 ∧
      W 6 4 = 0 ∧
      W 6 5 = 0 ∧
      W 6 6 = 0 ∧
      T = 0 := by
    simp only [flip] at *
    grind only
  obtain ⟨w9,w10,w11,w12,w13,w15,w16,w17,w18,w19,w20,w22,w23,w25,w26,w27,w29,w30,w31,w32,w33,w34,w36,w37,w38,w39,w40,w41,w43,w44,w45,w46,w47,w48,w49⟩ := all
  refine ⟨w49, fun i j => ?_⟩
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.reduceFinMk, hb.1, hb.2.1,
    hb.2.2, hp, w9,w10,w11,w12,w13,w15,w16,w17,w18,w19,w20,w22,w23,w25,w26,w27,w29,w30,w31,w32,w33,w34,w36,w37,w38,w39,w40,w41,w43,w44,w45,w46,w47,w48]

/-- The exact nonlinear quotient expressions exclude every nonzero error. -/
private lemma rigid_petrescu (hr : r^2 + r + 1 = 0) (hr4 : π₇ r = 4) (hu : π₇ u = 0)
    {U V : Sq7 R₇} (hb : based7 U) (hU : ∀ i j, π₇ (U i j) = 0)
    (hi : ∀ i j, (1 + U i j) * V i j = 1) (hg : edgeEq (cleared r u) U V)
    (hg' : edgeEq (flip (cleared r u)) (flip U) (flip V)) :
    ∀ i j, U i j = 0 := by
  have hz : based7 (tangent r u) :=
    ⟨by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl, rfl⟩
  have hzp : π₇ (tangent r u 1 1) ≠ 0 := by
    simp only [tangent, Matrix.cons_val, map_sub, map_add, map_mul, map_ofNat, map_pow, hu, hr4]
    grind only
  exact boundary_rigid hb hz hU hi hg hg' 1 1 hzp fun _ _ => boundary_kernel hr hr4 hu

private def sumDivZero (F : Sq7 ℂ) : Prop :=
  ∀ i k, i ≠ k → ∑ j, F i j / F k j = 0

private lemma edgeEq_of_sum {P U V : Sq7 R₇} {F : Sq7 ℂ}
    (hF : sumDivZero F) (hn : ∀ i j, F i j ≠ 0)
    (hi : ∀ i j, (1 + U i j) * V i j = 1)
    (hf : ∀ i j, ι (F i j) = (𝓞_ℂ_[7]).subtype (P i j * (1 + U i j))) : edgeEq P U V := by
  intro i k hik a c ha
  apply Subtype.ext
  let φ := (𝓞_ℂ_[7]).subtype
  change φ (∑ j, a j * (1 + U i j) * V k j) = φ 0
  rw [map_sum, map_zero]
  have he (j) : φ (a j * (1 + U i j) * V k j) = φ c * ι (F i j / F k j) := by
    rw [map_div₀, ← mul_div_assoc]
    apply (eq_div_iff (map_ne_zero_iff ι ι.injective |>.mpr (hn k j))).mpr
    have hφ (l) : ι (F l j) = φ (P l j * (1 + U l j)) := hf l j
    rw [hφ, hφ, ← map_mul, ← map_mul]
    apply congrArg φ
    calc
      _ = a j * P k j * (1 + U i j) * ((1 + U k j) * V k j) := by ring
      _ = _ := by rw [hi, ha]; ring
  simp_rw [he, ← mul_sum, ← map_sum, hF i k hik, map_zero, mul_zero]

private lemma cleared_eval {a b : ℂ} (hb : b ≠ 0) (hr : (r : ℂ_[7]) = ι a)
    (hu : (u : ℂ_[7]) = ι b) (i j : Fin 7) :
    (cleared r u i j : ℂ_[7]) = ι (b * petrescuMat a b i j) := by
  have hb' : ι b ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr hb
  fin_cases i <;> fin_cases j <;>
    simp [cleared, petrescuMat, hr, hu, hb', Matrix.cons_val, Matrix.of_apply] <;>
    ring


private lemma root_norm {K : Type} [NormedField K] {z : K} (h : z^2 + z + 1 = 0) :
    ‖z‖ = 1 := by
  have h3 : z^3 = 1 := by linear_combination (z - 1) * h
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : (3 : ℕ) ≠ 0)).mp
  rw [← norm_pow, h3, norm_one, one_pow]

private lemma root_ne {a : ℂ} (ha : a^2 + a + 1 = 0) : a ≠ 0 :=
  norm_ne_zero_iff.mp ((root_norm ha).symm ▸ one_ne_zero : ‖a‖ ≠ 0)

private lemma petrescu_ne {a b : ℂ} (ha : a^2 + a + 1 = 0) (hb : b ≠ 0)
    (i j : Fin 7) : petrescuMat a b i j ≠ 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [petrescuMat, Matrix.cons_val, Matrix.of_apply, root_ne ha, hb]

private lemma scale_sum {F : Sq7 ℂ} (h : sumDivZero F) {z : ℂ} (hz : z ≠ 0) :
    sumDivZero (fun i j => z * F i j) := by
  intro i k hik
  simpa only [mul_div_mul_left _ _ hz] using h i k hik

/-- Recover the exact equality from the normalized leading coefficients. Here the first row, the
first column and the (3,3) entry are already fixed. -/
private lemma near_petrescu {a b : ℂ} (ha : a^2 + a + 1 = 0)
    (h4 : red (ι a) = 4) (hb : b ≠ 0) (hv : ‖ι b‖ < 1)
    {F : Sq7 ℂ} (hn : ∀ i j, F i j ≠ 0) (hf : sumDivZero F) (hf' : sumDivZero (flip F))
    (hbase : based7 (fun i j => F i j - petrescuMat a b i j))
    (hclose : ∀ i j, ‖ι (F i j / petrescuMat a b i j - 1)‖ < 1) :
    ∀ i j, F i j = petrescuMat a b i j := by
  have ha' : ι a ^ 2 + ι a + 1 = 0 := by simpa using congrArg ι ha
  let r : R₇ := ⟨ι a, (mem_integers_iff _).mpr (root_norm ha').le⟩
  let u : R₇ := ⟨ι b, (mem_integers_iff _).mpr hv.le⟩
  have hr : r^2 + r + 1 = 0 := by
    apply Subtype.ext
    exact ha'
  have hr4 : π₇ r = 4 := (red_coe r).symm.trans h4
  have hu : π₇ u = 0 := (red_coe u).symm.trans ((red_eq_zero_iff hv.le).mpr hv)
  let U : Sq7 R₇ := fun i j =>
    ⟨ι (F i j / petrescuMat a b i j - 1), (mem_integers_iff _).mpr (hclose i j).le⟩
  have hU (i j) : π₇ (U i j) = 0 :=
    (red_coe _).symm.trans ((red_eq_zero_iff (hclose i j).le).mpr (hclose i j))
  have he (i j) : U i j = 0 ↔ F i j - petrescuMat a b i j = 0 := by
    rw [Subtype.ext_iff]
    change ι (F i j / petrescuMat a b i j - 1) = 0 ↔ _
    rw [map_eq_zero_iff ι ι.injective, sub_eq_zero, div_eq_one_iff_eq (petrescu_ne ha hb i j),
      sub_eq_zero]
  have hbased : based7 U := ⟨fun j => (he _ _).mpr (hbase.1 j),
    fun i => (he _ _).mpr (hbase.2.1 i), (he _ _).mpr hbase.2.2⟩
  have hi (i j) : ∃ v, (1 + U i j)*v = 1 := by
    rw [← isUnit_iff_exists_inv, ← IsLocalRing.residue_ne_zero_iff_isUnit, map_add, map_one, hU]
    simp
  choose V hV using hi
  let G : Sq7 ℂ := fun i j => b * F i j
  have hn' (i j) : G i j ≠ 0 := mul_ne_zero hb (hn i j)
  have hG (i j) : ι (G i j) = (𝓞_ℂ_[7]).subtype (cleared r u i j * (1 + U i j)) := by
    change ι (b * F i j) = (cleared r u i j : ℂ_[7]) * (1 + ι (F i j / petrescuMat a b i j - 1))
    rw [cleared_eval hb (show (r : ℂ_[7]) = ι a from rfl) rfl, map_sub, map_one,
      add_sub_cancel, ← map_mul]
    congr 1
    field_simp [petrescu_ne ha hb i j]
  have heq := rigid_petrescu hr hr4 hu hbased hU hV
    (edgeEq_of_sum (scale_sum hf hb) hn' hV hG)
    (edgeEq_of_sum (scale_sum hf' hb) (fun i j => hn' j i) (fun i j => hV j i) (fun i j => hG j i))
  exact fun i j => sub_eq_zero.mp ((he i j).mp (heq i j))


/-- Two local numbers have the same leading term. Neither side needs to be integral. -/
private def sameLead (x y : ℂ_[7]) : Prop :=
  y ≠ 0 ∧ ‖x / y‖ = 1 ∧ red (x / y) = 1

private lemma sameLead.refl {x : ℂ_[7]} (hx : x ≠ 0) : sameLead x x := by
  simp [sameLead, hx, red_one]

private lemma sameLead.norm_eq {x y : ℂ_[7]} (h : sameLead x y) : ‖x‖ = ‖y‖ := by
  have he := h.2.1
  rwa [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr h.1)] at he

private lemma sameLead.left_ne {x y : ℂ_[7]} (h : sameLead x y) : x ≠ 0 :=
  norm_ne_zero_iff.mp (h.norm_eq ▸ norm_ne_zero_iff.mpr h.1)

private lemma sameLead.inv {x y : ℂ_[7]} (h : sameLead x y) : sameLead x⁻¹ y⁻¹ := by
  refine ⟨inv_ne_zero h.1, ?_⟩
  rw [show x⁻¹ / y⁻¹ = (x / y)⁻¹ by rw [inv_div]; simp [div_eq_mul_inv, mul_comm],
    norm_inv, red_inv h.2.1, h.2.1, h.2.2, inv_one, inv_one]
  exact ⟨rfl,rfl⟩

private lemma sameLead.mul {x y u v : ℂ_[7]} (h : sameLead x y) (k : sameLead u v) :
    sameLead (x * u) (y * v) := by
  refine ⟨mul_ne_zero h.1 k.1, ?_⟩
  rw [← div_mul_div_comm, red_mul h.2.1.le k.2.1.le, norm_mul, h.2.1, k.2.1, h.2.2, k.2.2,
    one_mul, one_mul]
  exact ⟨rfl,rfl⟩

private lemma sameLead.div {x y u v : ℂ_[7]} (h : sameLead x y) (k : sameLead u v) :
    sameLead (x / u) (y / v) := by
  simpa only [div_eq_mul_inv] using h.mul k.inv

private lemma sameLead.symm {x y : ℂ_[7]} (h : sameLead x y) : sameLead y x := by
  refine ⟨h.left_ne, ?_⟩
  rw [← inv_div, norm_inv, red_inv h.2.1, h.2.1, h.2.2, inv_one, inv_one]
  exact ⟨rfl,rfl⟩

private lemma sameLead.trans {x y z : ℂ_[7]} (h : sameLead x y) (k : sameLead y z) :
    sameLead x z := by
  have e := h.mul k
  have nz := h.1
  have eq : x * y / (y * z) = x / z := by field_simp
  exact ⟨k.1, by rw [← eq]; exact e.2⟩

private lemma sameLead.close {x y : ℂ} (h : sameLead (ι x) (ι y)) : ‖ι (x / y - 1)‖ < 1 := by
  rw [map_sub, map_div₀, map_one]
  exact (red_eq_red_iff h.2.1.le (by simp : ‖(1 : ℂ_[7])‖ ≤ 1)).mp
    (h.2.2.trans red_one.symm)

private noncomputable def model7 (a : ℂ) (x : ℂ_[7]) (i j : Fin 7) : ℂ_[7] :=
  ι (petrescuMat a 1 i j) *
    (if (i = 3 ∨ i = 4) ∧ (j = 3 ∨ j = 4) then x
     else if (i = 5 ∨ i = 6) ∧ (j = 5 ∨ j = 6) then x⁻¹ else 1)

private lemma model7_map (a b : ℂ) (i j : Fin 7) :
    model7 a (ι b) i j = ι (petrescuMat a b i j) := by
  fin_cases i <;> fin_cases j <;> simp [model7, petrescuMat, Matrix.cons_val, Matrix.of_apply]

private lemma model7_zero (a : ℂ) (x : ℂ_[7]) (i : Fin 7) :
    model7 a x i 0 = ι (petrescuMat a 1 i 0) ∧
    model7 a x 0 i = ι (petrescuMat a 1 0 i) := by
  simp [model7]
  exact ⟨rfl,rfl⟩

private lemma model7_param (a : ℂ) (x : ℂ_[7]) : model7 a x 3 3 = x := by
  simp [model7, petrescuMat, Matrix.cons_val, Matrix.of_apply]

private lemma model7_change {a : ℂ} (ha : a^2 + a + 1 = 0) {x y : ℂ_[7]}
    (h : sameLead x y) (i j : Fin 7) : sameLead (model7 a x i j) (model7 a y i j) := by
  unfold model7
  apply sameLead.mul (sameLead.refl ((map_ne_zero_iff ι ι.injective).mpr
    (petrescu_ne ha one_ne_zero i j)))
  split_ifs
  · exact h
  · exact h.inv
  · exact sameLead.refl one_ne_zero


private lemma norm_anchor {a : ℂ} (ha : a^2 + a + 1 = 0) (i : Fin 7) :
    ‖petrescuMat a 1 i (0 : Fin 7)‖ = 1 ∧ ‖petrescuMat a 1 (0 : Fin 7) i‖ = 1 := by
  fin_cases i <;> simp [petrescuMat, Matrix.cons_val, Matrix.of_apply, root_norm ha]

private lemma scaled_orth {F : Sq7 ℂ} (hf : sumDivZero F) {d e : Fin 7 → ℂ}
    (_hd : ∀ i, d i ≠ 0) (he : ∀ i, e i ≠ 0) :
    sumDivZero (fun i j => d i * F i j * e j) := by
  intro i k hik
  calc
    _ = (d i / d k) * ∑ j, F i j / F k j := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by rw [mul_div_mul_right _ _ (he j), div_mul_div_comm]
    _ = 0 := by rw [hf i k hik, mul_zero]

/-- Only the leading terms after local row and column scaling are required to agree; the local
parameter need not lie in the image of ι. -/
private def leadingForm (F : Sq7 ℂ) : Prop :=
  ∃ (a : ℂ) (x : ℂ_[7]) (L R : Fin 7 → ℂ_[7]),
    a^2 + a + 1 = 0 ∧ red (ι a) = 4 ∧ ‖x‖ < 1 ∧
    ∀ i j, sameLead (ι (F i j)) (L i * model7 a x i j * R j)

private def exactForm (F : Sq7 ℂ) : Prop :=
  ∃ (a b : ℂ) (d e : Fin 7 → ℂ), a^2 + a + 1 = 0 ∧ ‖b‖ = 1 ∧ 0 < val (ι b) ∧
    (∀ i, ‖d i‖ = 1) ∧ (∀ i, ‖e i‖ = 1) ∧ ∀ i j, F i j = d i * petrescuMat a b i j * e j

private lemma anchor_lead {v p : ℂ} {l r : ℂ_[7]} (h : sameLead (ι v) (l * ι p * r)) :
    sameLead (ι (p/v)) (l*r)⁻¹ := by
  obtain ⟨hlp,hr⟩ := mul_ne_zero_iff.mp h.1
  obtain ⟨hl,hp⟩ := mul_ne_zero_iff.mp hlp
  have e : ι p / (l * ι p * r) = (l*r)⁻¹ := by field_simp
  rw [map_div₀, ← e]
  exact (sameLead.refl hp).div h

private lemma normalized_lead {F : Sq7 ℂ} {a : ℂ} {x : ℂ_[7]} {L R : Fin 7 → ℂ_[7]}
    (h : ∀ i j, sameLead (ι (F i j)) (L i * model7 a x i j * R j)) (i j : Fin 7) :
    sameLead (ι (petrescuMat a 1 i 0 / F i 0 * F i j *
      (petrescuMat a 1 0 j / F 0 j / (petrescuMat a 1 0 0 / F 0 0)))) (model7 a x i j) := by
  have hd (k) : sameLead (ι (petrescuMat a 1 k 0 / F k 0)) (L k * R 0)⁻¹ :=
    anchor_lead (by rw [← (model7_zero a x k).1]; exact h k 0)
  have he : sameLead (ι (petrescuMat a 1 0 j / F 0 j)) (L 0 * R j)⁻¹ :=
    anchor_lead (by rw [← (model7_zero a x j).2]; exact h 0 j)
  have e := ((hd i).mul (h i j)).mul (he.div (hd 0))
  have hl (k) := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (h k 0).1).1).1
  have hr (k) := (mul_ne_zero_iff.mp (h 0 k).1).2
  rw [map_mul, map_mul, map_div₀ ι (petrescuMat a 1 0 j / F 0 j)]
  convert e using 1
  field_simp [hl,hr]
  rfl


private lemma exact_of_leading {F : Sq7 ℂ} (hn : ∀ i j, ‖F i j‖ = 1)
    (hf : sumDivZero F) (hf' : sumDivZero (flip F)) (h : leadingForm F) : exactForm F := by
  obtain ⟨a,x,L,R,ha,h4,hx,hlead⟩ := h
  let d (i : Fin 7) := petrescuMat a 1 i (0 : Fin 7) / F i 0
  let e (j : Fin 7) := petrescuMat a 1 (0 : Fin 7) j / F 0 j / d 0
  have hd (i) : ‖d i‖ = 1 := by unfold d; rw [norm_div, (norm_anchor ha i).1, hn, div_one]
  have he (j) : ‖e j‖ = 1 := by
    unfold e
    rw [norm_div, norm_div, (norm_anchor ha j).2, hn, hd, div_one, div_one]
  have hd' (i) := norm_ne_zero_iff.mp ((hd i).trans_ne one_ne_zero)
  have he' (j) := norm_ne_zero_iff.mp ((he j).trans_ne one_ne_zero)
  have hn' (i j) := norm_ne_zero_iff.mp ((hn i j).trans_ne one_ne_zero)
  let G : Sq7 ℂ := fun i j => d i * F i j * e j
  have hG (i j) : sameLead (ι (G i j)) (model7 a x i j) := normalized_lead hlead i j
  have hGn (i j) : G i j ≠ 0 := mul_ne_zero (mul_ne_zero (hd' i) (hn' i j)) (he' j)
  have hrow : sumDivZero G := scaled_orth hf hd' he'
  have hcol : sumDivZero (flip G) := by
    have : flip G = fun i j => e i * flip F i j * d j := by
      funext i j
      simp [G, flip]
      ring
    rw [this]
    exact scaled_orth hf' he' hd'
  let b := G 3 3
  have hb : b ≠ 0 := hGn 3 3
  have hbx : sameLead (ι b) x := (model7_param a x) ▸ hG 3 3
  have hb1 : ‖b‖ = 1 := by
    dsimp only [b, G]
    rw [norm_mul, norm_mul, hd, hn, he, mul_one, mul_one]
  have hv : ‖ι b‖ < 1 := hbx.norm_eq.trans_lt hx
  have hb0 : based7 (fun i j => G i j - petrescuMat a b i j) := by
    refine ⟨fun j => sub_eq_zero.mpr ?_, fun i => sub_eq_zero.mpr ?_, sub_eq_zero.mpr ?_⟩
    · have hh : petrescuMat a b (0 : Fin 7) j = petrescuMat a 1 (0 : Fin 7) j :=
        ι.injective ((model7_map a b 0 j).symm.trans (model7_zero a _ j).2)
      change d 0 * F 0 j * (petrescuMat a 1 (0 : Fin 7) j / F 0 j / d 0) =
        petrescuMat a b (0 : Fin 7) j
      rw [hh]
      field_simp [hd', hn']
    · have hh : petrescuMat a b i (0 : Fin 7) = petrescuMat a 1 i (0 : Fin 7) :=
        ι.injective ((model7_map a b i 0).symm.trans (model7_zero a _ i).1)
      have he0 : e 0 = 1 := div_self (hd' 0)
      change d i * F i 0 * e 0 = petrescuMat a b i (0 : Fin 7)
      rw [he0, mul_one, hh]
      exact div_mul_cancel₀ _ (hn' i 0)
    · rfl
  have eq := near_petrescu ha h4 hb hv hGn hrow hcol hb0 (by
    intro i j
    have ht := (hG i j).trans (model7_change ha hbx.symm i j)
    rw [model7_map] at ht
    exact ht.close)
  refine ⟨a,b,fun i => (d i)⁻¹,fun j => (e j)⁻¹,ha,hb1,
    (val_pos_iff hbx.left_ne).mpr hv,fun i => by simp [hd],fun i => by simp [he],?_⟩
  intro i j
  rw [← eq]
  dsimp only [G]
  field_simp [hd', he']


private def reverseBlocks : Equiv.Perm (Fin 7) where
  toFun := ![1,0,2,5,6,3,4]
  invFun := ![1,0,2,5,6,3,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private noncomputable def undoPhase (a : ℂ) : Fin 7 → ℂ := ![a^2,a,1,1,1,1,1]

set_option maxHeartbeats 1400000 in
/-- If the leading-term normalization uses the entrywise inverse, swap A and D simultaneously; this
keeps the valuation of the parameter b positive. -/
private lemma undo_inverse {a b : ℂ} (ha : a^2 + a + 1 = 0) (hb : b ≠ 0) (i j : Fin 7) :
    (petrescuMat a b i j)⁻¹ =
      undoPhase a i * petrescuMat (a^2) b (reverseBlocks i) (reverseBlocks j) * undoPhase a j := by
  apply inv_eq_of_mul_eq_one_right
  have h3 : a^3 = 1 := by linear_combination (a-1)*ha
  fin_cases i <;> fin_cases j <;>
    simp [petrescuMat, undoPhase, reverseBlocks, Matrix.cons_val, Matrix.of_apply, hb] <;>
    ring_nf <;> grind only

private def permForm (F : Sq7 ℂ) : Prop :=
  ∃ σ τ : Equiv.Perm (Fin 7), exactForm fun i j => F (σ i) (τ j)

private lemma inverse_permForm {F : Sq7 ℂ} (h : exactForm fun i j => (F i j)⁻¹) :
    permForm F := by
  obtain ⟨a,b,d,e,ha,hb,hv,hd,he,hh⟩ := h
  have hp (i) : ‖undoPhase a i‖ = 1 := by
    fin_cases i <;> simp [undoPhase, Matrix.cons_val, norm_pow, root_norm ha]
  have hb0 : b ≠ 0 := norm_ne_zero_iff.mp (hb.trans_ne one_ne_zero)
  let σ := reverseBlocks.symm
  refine ⟨σ,σ,a^2,b,fun i => (d (σ i))⁻¹ * undoPhase a (σ i),
    fun i => undoPhase a (σ i) * (e (σ i))⁻¹,?_,hb,hv,?_,?_,?_⟩
  · linear_combination (a^2-a+1)*ha
  · intro i
    simp [hd,hp]
  · intro i
    simp [he,hp]
  intro i j
  have hx := congrArg Inv.inv (hh (σ i) (σ j))
  simp only [inv_inv, mul_inv, undo_inverse ha hb0, σ, Equiv.apply_symm_apply] at hx
  simpa only [σ, mul_assoc] using hx

private lemma sumDiv_inv {F : Sq7 ℂ} (h : sumDivZero F) :
    sumDivZero fun i j => (F i j)⁻¹ := by
  intro i k hik
  simpa only [div_eq_mul_inv, inv_inv, mul_comm] using h k i hik.symm

private lemma permForm_of_leading {F : Sq7 ℂ} (hn : ∀ i j, ‖F i j‖ = 1)
    (hf : sumDivZero F) (hf' : sumDivZero (flip F))
    (hl : leadingForm F ∨ leadingForm fun i j => (F i j)⁻¹) : permForm F := by
  rcases hl with hl | hl
  · exact ⟨Equiv.refl _, Equiv.refl _, exact_of_leading hn hf hf' hl⟩
  apply inverse_permForm
  exact exact_of_leading (by intro i j; simp [hn]) (sumDiv_inv hf) (sumDiv_inv hf') hl


variable {H : Matrix (ZMod 7) (ZMod 7) ℂ}

/-- The normal form of the residual leading coefficients, including the option of passing to the
entrywise inverse. -/
private def lead_or_inverse (H : Matrix (ZMod 7) (ZMod 7) ℂ) : Prop :=
  ∃ σ τ : Equiv.Perm (ZMod 7),
    leadingForm (fun i j => H (σ i) (τ j)) ∨ leadingForm (fun i j => (H (σ i) (τ j))⁻¹)

private lemma sumDiv_perm (h : CHad H) (σ τ : Equiv.Perm (ZMod 7)) :
    sumDivZero (fun i j => H (σ i) (τ j)) := by
  intro i k hik
  have hs := h.row_orth (σ i) (σ k)
  rw [ite_eq_right (σ.injective.ne hik)] at hs
  exact (Equiv.sum_comp τ (fun j => H (σ i) j / H (σ k) j)).trans hs

private lemma petrescu_of_lead (h : CHad H) (hl : lead_or_inverse H) :
    ∃ (r u : ℂ) (σ τ : Equiv.Perm (ZMod 7)) (d₁ d₂ : ZMod 7 → ℂ),
      r ^ 2 + r + 1 = 0 ∧ ‖u‖ = 1 ∧ 0 < val (ι u) ∧
      (∀ i, ‖d₁ i‖ = 1) ∧ (∀ j, ‖d₂ j‖ = 1) ∧
      ∀ i j, H i j = d₁ i * petrescuMat r u (σ i) (τ j) * d₂ j := by
  obtain ⟨σ,τ,h0⟩ := hl
  obtain ⟨p,q,a,b,d,e,ha,hb,hv,hd,he,hh⟩ := permForm_of_leading
    (fun i j => h.norm_one (σ i) (τ j)) (sumDiv_perm h σ τ) (sumDiv_perm h.transpose τ σ) h0
  let s : Equiv.Perm (ZMod 7) := Equiv.trans p σ
  let t : Equiv.Perm (ZMod 7) := Equiv.trans q τ
  refine ⟨a,b,s.symm,t.symm,fun i => d (s.symm i),fun j => e (t.symm j),ha,hb,hv,
    fun _ => hd _,fun _ => he _,fun i j => ?_⟩
  have h' (i j : ZMod 7) : H (s i) (t j) = d i * petrescuMat a b i j * e j := hh i j
  simpa only [Equiv.apply_symm_apply] using h' (s.symm i) (t.symm j)

end Boundary


section ThreeCore

open Finset
private abbrev Three := Fin 3 → k7
private abbrev Block := Matrix (Fin 3) (Fin 3) k7

private def nodes (h : Three) : Prop := (∀ i, h i ≠ 0) ∧ ∑ i, h i = 0

private def gramCore (h k : Three) (M N : Block) : Prop :=
  ∀ i l, ∑ j, M i j * N l j / k j = -2 * (h i + h l)

private def core (h k : Three) (M N : Block) : Prop :=
  nodes h ∧ nodes k ∧ (∀ i j, M i j * N i j = h i * k j) ∧
  (∀ i, ∑ j, M i j = h i) ∧ (∀ j, ∑ i, M i j = k j) ∧
  (∀ i, ∑ j, N i j = h i) ∧ (∀ j, ∑ i, N i j = k j) ∧
  gramCore h k M N ∧ gramCore k h Mᵀ Nᵀ

variable {h k : Three} {M N : Block}

private lemma gramCore.swap (g : gramCore h k M N) : gramCore h k N M := by
  intro i j
  simpa only [mul_comm,add_comm] using g j i

private lemma core.swap (g : core h k M N) : core h k N M := by
  obtain ⟨hh,hk,hm,mr,mc,nr,nc,gr,gc⟩ := g
  exact ⟨hh,hk,fun i j => (mul_comm _ _).trans (hm i j),nr,nc,mr,mc,gr.swap,gc.swap⟩

private lemma core.flip (g : core h k M N) : core k h Mᵀ Nᵀ := by
  obtain ⟨hh,hk,hm,mr,mc,nr,nc,gr,gc⟩ := g
  exact ⟨hk,hh,fun i j => (hm j i).trans (mul_comm _ _),mc,mr,nc,nr,gc,gr⟩

private lemma gramCore.singular (g : gramCore h k M N) (hk : nodes k) :
    M.det = 0 ∨ N.det = 0 := by
  have he : M * diagonal (fun j => (k j)⁻¹) * Nᵀ =
      Matrix.of (fun i l => -2 * (h i + h l)) := by
    ext i l
    rw [Matrix.mul_apply, Matrix.of_apply, ← g i l]
    exact sum_congr rfl fun j _ => by rw [Matrix.mul_diagonal, transpose_apply, div_eq_mul_inv]; ring
  have he' := congrArg Matrix.det he
  rw [det_mul,det_mul,det_diagonal,det_transpose] at he'
  have hz : (Matrix.of (fun i l => -2 * (h i + h l)) : Block).det = 0 := by
    rw [det_fin_three]
    simp only [Matrix.of_apply]
    ring
  rw [hz] at he'
  exact (mul_eq_zero.mp he').imp_left fun h' =>
    (mul_eq_zero.mp h').resolve_right (prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (hk.1 i))

private lemma nodes.diff (hh : nodes h) : ∃ i j, h i ≠ h j := by
  by_contra! hn
  have e := hh.2
  rw [Fin.sum_univ_three,hn 1 0,hn 2 0] at e
  exact hh.1 0 (by grind only)

private lemma three_line {h w v : Three} (hh : nodes h) (hw : w ≠ 0)
    (hs : ∑ i, w i = 0) (he : ∑ i, w i * h i = 0)
    (hv : ∑ i, v i = 0) (hp : ∑ i, w i * v i = 0) :
    ∀ i, v i * h 0 = h i * v 0 := by
  have hh' := hh.2
  have h0 := hh.1 0
  rw [Fin.sum_univ_three] at hs he hv hp hh'
  have hd : w 1 ≠ w 2 := by
    intro h
    apply hw
    funext i
    fin_cases i <;> simp only [Pi.zero_apply,Fin.zero_eta,Fin.reduceFinMk] <;> grind only
  intro i
  fin_cases i <;> simp only [Fin.zero_eta,Fin.reduceFinMk] <;> grind only

private lemma core.column (g : core h k M N) (hs : M.det = 0) (i j : Fin 3) :
    (3*M i j - h i - k j)*h 0 = h i * (3*M 0 j - h 0 - k j) := by
  obtain ⟨hh,hk,-,mr,mc,-,-,gr,-⟩ := g
  obtain ⟨w,hw,hwM⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hs
  have he (j) : ∑ a, w a * M a j = 0 := congrFun hwM j
  have he' (v : Fin 3 → k7) : ∑ a, w a * (∑ j, M a j * v j) = 0 := by
    simp_rw [mul_sum, ← mul_assoc]
    rw [sum_comm]
    simp_rw [← sum_mul, he,zero_mul,sum_const_zero]
  have hw1 : ∑ a, w a * h a = 0 := by simpa [mr] using he' (fun _ => 1)
  have hw0 : ∑ a, w a = 0 := by
    have h1 (a) : ∑ j, M a j * (N 0 j / k j) = -2 * (h a + h 0) := by
      simp_rw [← mul_div_assoc]
      exact gr a 0
    have h2 := he' (fun j => N 0 j / k j)
    simp_rw [h1, mul_left_comm (w _) (-2 : k7), ← mul_sum, mul_add, sum_add_distrib, hw1,
      ← sum_mul] at h2
    have := hh.1 0
    grind only
  apply three_line (v := fun a => 3*M a j - h a - k j) hh hw hw0 hw1 _ _ i
  · rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,mc,hh.2,sum_const,card_univ,Fintype.card_fin]
    ring
  · simp_rw [mul_sub, sum_sub_distrib, mul_left_comm (w _) (3 : k7), ← mul_sum,
      he, hw1, ← sum_mul,hw0]
    ring

/-- Choose the singular 3 × 3 block in one of the two directions. Its left and right kernels alone
give the denominators of the rational expressions; no family of nodes is required to be pairwise
distinct. -/
private lemma core.formula (g : core h k M N) (hs : M.det = 0) :
    ∃ u : k7, ∀ i j, 3*M i j = h i + k j + u*h i*k j := by
  refine ⟨(3*M 0 0 - h 0 - k 0)/(h 0*k 0),fun i j => ?_⟩
  have hx := g.column hs i j
  have hy := g.flip.column (by rw [det_transpose,hs]) j 0
  simp only [transpose_apply] at hy
  field_simp [g.1.1 0,g.2.1.1 0]
  linear_combination k 0*hx + h i*hy


private noncomputable def lin3 (h : Three) := h 0*h 1 + h 1*h 2 + h 2*h 0
private noncomputable def prod3 (h : Three) := h 0*h 1*h 2

private lemma nodes.prod_ne (hh : nodes h) : prod3 h ≠ 0 :=
  mul_ne_zero (mul_ne_zero (hh.1 _) (hh.1 _)) (hh.1 _)

private lemma nodes.cubic (hh : nodes h) (i : Fin 3) :
    h i ^ 3 + lin3 h * h i - prod3 h = 0 := by
  have hs := hh.2
  rw [Fin.sum_univ_three] at hs
  unfold lin3 prod3
  fin_cases i <;> simp only [Fin.zero_eta, Fin.reduceFinMk] <;> grind only

private def cubic3 (h k : Three) (u : k7) : Prop :=
  ∀ i, let t := h i;
       -(1 + lin3 k*u^2 + prod3 k*u^3)*t^3 + (4*lin3 k*u - prod3 k*u^2)*t^2 +
         (5*lin3 k + prod3 k*u)*t + prod3 k = 0

private lemma clear_three {a b c t u r s w : k7} (hs : a+b+c = 0) (ht : t ≠ 0)
    (h1 : (t+a+u*t*a)*r = 3*t*a) (h2 : (t+b+u*t*b)*s = 3*t*b)
    (h3 : (t+c+u*t*c)*w = 3*t*c) (h4 : r+s+w = t) :
    -(1 + (a*b+b*c+c*a)*u^2 + a*b*c*u^3)*t^3 +
      (4*(a*b+b*c+c*a)*u - a*b*c*u^2)*t^2 +
      (5*(a*b+b*c+c*a) + a*b*c*u)*t + a*b*c = 0 := by
  have e : 3*(a*(t+b+u*t*b)*(t+c+u*t*c)+b*(t+a+u*t*a)*(t+c+u*t*c)+c*(t+a+u*t*a)*(t+b+u*t*b)) -
      (t+a+u*t*a)*(t+b+u*t*b)*(t+c+u*t*c) = 0 := by
    apply mul_left_cancel₀ ht
    rw [mul_zero]
    linear_combination (t+a+u*t*a)*(t+b+u*t*b)*(t+c+u*t*c)*h4 -
      (t+b+u*t*b)*(t+c+u*t*c)*h1 - (t+a+u*t*a)*(t+c+u*t*c)*h2 - (t+a+u*t*a)*(t+b+u*t*b)*h3
  clear h1 h2 h3 h4
  grind only

private lemma core.cubic (g : core h k M N) {u : k7}
    (he : ∀ i j, 3*M i j = h i + k j + u*h i*k j) : cubic3 h k u := by
  obtain ⟨hh,hk,hm,-,-,hn,-⟩ := g
  intro i
  have hr (j) : (h i + k j + u*h i*k j)*N i j = 3*h i*k j := by
    rw [← he, mul_assoc,hm,mul_assoc]
  exact clear_three (by rw [← Fin.sum_univ_three]; exact hk.2) (hh.1 i) (hr 0) (hr 1) (hr 2)
    ((Fin.sum_univ_three _).symm.trans (hn i))

private lemma distinguish_three {a b c x y z : k7}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) (hx : a*x^2 + b*x + c = 0)
    (hy : a*y^2 + b*y + c = 0) (hz : a*z^2 + b*z + c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have h (t : k7) (ht : x ≠ t) (h' : a*t^2+b*t+c = 0) : a*(x+t)+b = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr ht)
    linear_combination hx - h'
  have h1 := h y hxy hy
  have h2 := h z hxz hz
  have ha : a = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hyz)
    linear_combination h1 - h2
  simp [ha] at h1
  simp [ha,h1] at hx
  exact ⟨ha,h1,hx⟩

private lemma cubic3.coeff (hh : nodes h) (hi : Function.Injective h)
    {u : k7} (hc : cubic3 h k u) :
    4*lin3 k*u - prod3 k*u^2 = 0 ∧
    5*lin3 k + prod3 k*u + (1 + lin3 k*u^2 + prod3 k*u^3)*lin3 h = 0 ∧
    prod3 k - (1 + lin3 k*u^2 + prod3 k*u^3)*prod3 h = 0 := by
  have e (i) :
      (4*lin3 k*u - prod3 k*u^2)*h i^2 +
      (5*lin3 k + prod3 k*u + (1 + lin3 k*u^2 + prod3 k*u^3)*lin3 h)*h i +
      (prod3 k - (1 + lin3 k*u^2 + prod3 k*u^3)*prod3 h) = 0 := by
    have hci := hc i
    dsimp only at hci
    linear_combination hci + (1 + lin3 k*u^2 + prod3 k*u^3)*hh.cubic i
  exact distinguish_three (hi.ne (by decide : (0 : Fin 3) ≠ 1)) (hi.ne (by decide : (1 : Fin 3) ≠ 2))
    (hi.ne (by decide : (0 : Fin 3) ≠ 2)) (e 0) (e 1) (e 2)

private lemma nodes.collision (hh : nodes h) (hi : ¬ Function.Injective h) :
    ∃ i, lin3 h = -3*h i^2 ∧ prod3 h = -2*h i^3 := by
  unfold Function.Injective at hi
  push Not at hi
  obtain ⟨i,j,hij,hn⟩ := hi
  refine ⟨i,?_⟩
  have hs := hh.2
  rw [Fin.sum_univ_three] at hs
  unfold lin3 prod3
  fin_cases i <;> fin_cases j <;> simp at hij hn ⊢ <;> grind only


private lemma cubic3.no_one_collision (hh : nodes h) (hk : nodes k) (hi : Function.Injective h)
    {u : k7} (hc : cubic3 h k u) (hc' : cubic3 k h u) : Function.Injective k := by
  by_contra hn
  obtain ⟨i,hb,hd⟩ := hk.collision hn
  obtain ⟨h1,h2,h3⟩ := hc.coeff hh hi
  have hn' := hk.1 i
  have he := hc' i
  dsimp only at he
  rw [hb,hd] at h1 h2 h3
  by_cases hu : u = 0
  · rw [hu] at h2 h3 he
    grind only
  have ht : 1 + k i*u = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hn') hu)
    linear_combination (norm := grind only) 4 * h1
  have hz : 1 + -3*k i^2*u^2 + -2*k i^3*u^3 = 0 := by
    rw [mul_assoc,← mul_pow, mul_assoc,← mul_pow,eq_neg_of_add_eq_zero_right ht]
    grind only
  rw [hz,zero_mul,sub_zero] at h3
  exact hn' (by grind only)

private lemma cubic3.simple (hh : nodes h) (hk : nodes k) (hi : Function.Injective h)
    {u : k7} (hc : cubic3 h k u) (hc' : cubic3 k h u) :
    u = 0 ∧ lin3 h = 0 ∧ lin3 k = 0 ∧ prod3 h = prod3 k := by
  have hi' := hc.no_one_collision hh hk hi hc'
  obtain ⟨h1,h2,h3⟩ := hc.coeff hh hi
  obtain ⟨h4,h5,h6⟩ := hc'.coeff hk hi'
  have hu : u = 0 := by
    by_contra hn
    have hb : 4*lin3 k - prod3 k*u = 0 := by
      apply mul_right_cancel₀ hn
      linear_combination h1
    have ha : 4*lin3 h - prod3 h*u = 0 := by
      apply mul_right_cancel₀ hn
      linear_combination h4
    have ht : prod3 h*(5*lin3 k + prod3 k*u) + prod3 k*lin3 h = 0 := by
      linear_combination prod3 h*h2 + lin3 h*h3
    have hx := hh.prod_ne
    have hy := hk.prod_ne
    have hz : prod3 h * prod3 k * u = 0 := by
      linear_combination (norm := grind only) -4 * (4*ht - 5*prod3 h*hb - prod3 k*ha)
    exact mul_ne_zero (mul_ne_zero hx hy) hn hz
  rw [hu] at h2 h3 h5
  grind only

private lemma core.cases (g : core h k M N) (hs : M.det = 0) :
    ((¬ Function.Injective h) ∧ (¬ Function.Injective k)) ∨
    (Function.Injective h ∧ Function.Injective k ∧ lin3 h = 0 ∧ lin3 k = 0 ∧
      prod3 h = prod3 k ∧ ∀ i j, 3*M i j = h i + k j) := by
  obtain ⟨u,hu⟩ := g.formula hs
  have hc := g.cubic hu
  have hc' := g.flip.cubic (u := u) (fun i j => by
    rw [transpose_apply, hu]
    ring)
  by_cases hi : Function.Injective h
  · obtain ⟨rfl,ha,hb,he⟩ := hc.simple g.1 g.2.1 hi hc'
    exact Or.inr ⟨hi,hc.no_one_collision g.1 g.2.1 hi hc',ha,hb,he,by simpa using hu⟩
  exact Or.inl ⟨hi,fun hi' => hi (hc'.no_one_collision g.2.1 g.1 hi' hc)⟩


private lemma double_root {a b m n : k7} (ha : a ≠ 0) (hb : b ≠ 0)
    (hm : m*n = a*b) (hr : (a-2*m)*(a-2*n) = a*(-2*b))
    (hc : (b-2*m)*(b-2*n) = (-2*a)*b) : a = b ∧ m^2 = -a^2 := by
  have h1 : a-2*(m+n)+6*b = 0 := by
    apply mul_left_cancel₀ ha
    linear_combination hr - 4*hm
  have h2 : b-2*(m+n)+6*a = 0 := by
    apply mul_left_cancel₀ hb
    linear_combination hc - 4*hm
  grind only

private lemma nodes.arrange (hh : nodes h) (hi : Function.Injective h) (hl : lin3 h = 0)
    {z : k7} (he : prod3 h = z^3) :
    ∃ p : Equiv.Perm (Fin 3), ∀ i, h (p i) = ![4*z,2*z,z] i := by
  have hs (i) : h i = 4*z ∨ h i = 2*z ∨ h i = z := by
    have hc := hh.cubic i
    rw [hl,he] at hc
    have h0 : (h i-4*z)*(h i-2*z)*(h i-z) = 0 := by grind only
    simpa only [mul_eq_zero,sub_eq_zero,or_assoc] using h0
  have hp (i) : ∃ j : Fin 3, h i = ![4*z,2*z,z] j := by
    rcases hs i with e|e|e
    · exact ⟨0,e⟩
    · exact ⟨1,e⟩
    · exact ⟨2,e⟩
  choose p hp using hp
  have hpi : Function.Injective p := by
    intro i j hij
    apply hi
    rw [hp i,hp j,hij]
  let e := Equiv.ofBijective p (Finite.injective_iff_bijective.mp hpi)
  exact ⟨e.symm,fun i => (hp _).trans (congrArg ![4*z,2*z,z] (e.apply_symm_apply i))⟩

private lemma nodes.repeated (hh : nodes h) (hi : ¬Function.Injective h) :
    ∃ p : Equiv.Perm (Fin 3), h (p 1) = h (p 0) ∧ h (p 2) = -2*h (p 0) := by
  unfold Function.Injective at hi
  push Not at hi
  obtain ⟨i,j,hij,hn⟩ := hi
  let p := Equiv.swap (0 : Fin 3) i
  have he : p 0 = i := Equiv.swap_apply_left _ _
  have h0 : p.symm j ≠ 0 := fun e => hn (he.symm.trans
    ((congrArg p e.symm).trans (p.apply_symm_apply j)))
  let q := (Equiv.swap 1 (p.symm j)).trans p
  have hq0 : q 0 = i := by simp [q, Equiv.swap_apply_of_ne_of_ne, h0.symm, he]
  have hq1 : q 1 = j := by simp [q]
  have hs := (Equiv.sum_comp q h).trans hh.2
  rw [Fin.sum_univ_three,hq1,hq0,hij] at hs
  exact ⟨q,by rw [hq0,hq1,hij],by rw [hq0,hij]; grind only⟩

end ThreeCore


section Faces

open Finset

private abbrev Slot := Fin 3 ⊕ Fin 2 ⊕ Fin 2
private abbrev G (i : Fin 3) : Slot := .inl i
private abbrev A (i : Fin 2) : Slot := .inr (.inl i)
private abbrev D (i : Fin 2) : Slot := .inr (.inr i)
private abbrev Table (K : Type) := Slot → Slot → K

private def flatIndex : Slot ≃ ZMod 7 :=
  ((Equiv.refl (Fin 3)).sumCongr finSumFinEquiv).trans finSumFinEquiv

private def exponent : Table ℤ
  | .inr (.inl _), .inr (.inl _) => 1
  | .inr (.inr _), .inr (.inr _) => -1
  | _, _ => 0

private def level : Slot → ℤ
  | .inl _ => 1
  | .inr (.inl _) => 2
  | .inr (.inr _) => 0

private def offset (i l : Slot) := if level i < level l then (1 : ℤ) else 0

private def atMin (i l j : Slot) : Prop := offset i l + exponent i j - exponent l j = 0

private instance (i l j : Slot) : Decidable (atMin i l j) := by unfold atMin; infer_instance

private lemma ranges (i l j : Slot) :
    offset i l + exponent i j - exponent l j = 0 ∨
    offset i l + exponent i j - exponent l j = 1 := by
  revert i l j
  decide

private lemma exponent_comm (i j : Slot) : exponent i j = exponent j i := by
  revert i j
  decide

private def edgeRows {I : Type} [Fintype I] (B : I → I → ℂ_[7]) : Prop :=
  ∀ i l, i ≠ l → ∑ j, B i j / B l j = 0

private def rowsAtMin (U : Table k7) : Prop :=
  ∀ i l, i ≠ l → ∑ j, (if atMin i l j then U i j / U l j else 0) = 0

private def face (U : Table k7) : Prop :=
  (∀ i j, U i j ≠ 0) ∧ rowsAtMin U ∧ rowsAtMin (flip U)

private def physical (X : Table ℂ_[7]) : Prop :=
  (∀ i j, X i j ≠ 0) ∧ edgeRows X ∧ edgeRows (flip X) ∧
  (∀ i l, i ≠ l → ∀ c : ℂ_[7], ¬ ∀ j, j ≠ G 0 → j ≠ G 1 → X i j = c * X l j)

private def initialTable (X : Table ℂ_[7]) (t : ℂ_[7]) (U : Table k7) : Prop :=
  ∀ i j, ‖X i j / t ^ exponent i j‖ = 1 ∧ red (X i j / t ^ exponent i j) = U i j

variable {X : Table ℂ_[7]} {t : ℂ_[7]} {U : Table k7}

private lemma initialTable.flip (h : initialTable X t U) :
    initialTable (_root_.flip X) t (_root_.flip U) := by
  intro i j
  rw [exponent_comm]
  exact h j i

private lemma initialTable.ratios (h : initialTable X t U) (ht : t ≠ 0) (hv : ‖t‖ < 1)
    (i l j : Slot) :
    ‖t ^ offset i l * (X i j / X l j)‖ ≤ 1 ∧
    red (t ^ offset i l * (X i j / X l j)) = if atMin i l j then U i j / U l j else 0 := by
  let Y (a : Slot) := X a j / t ^ exponent a j
  have e : t ^ offset i l * (X i j / X l j) =
      t ^ (offset i l + exponent i j - exponent l j) * (Y i / Y l) := by
    unfold Y
    rw [zpow_sub₀ ht,zpow_add₀ ht]
    field_simp
  have hy (a) : ‖Y a‖ = 1 := (h a j).1
  have he (a) : red (Y a) = U a j := (h a j).2
  have hu : ‖Y i / Y l‖ = 1 := by rw [norm_div,hy,hy,div_one]
  rw [e]
  rcases ranges i l j with hr|hr
  · rw [ite_eq_left (show atMin i l j from hr),hr,zpow_zero,one_mul]
    refine ⟨hu.le,?_⟩
    rw [div_eq_mul_inv,red_mul (hy i).le (by rw [norm_inv,hy,inv_one]),
      red_inv (hy l),he,he,div_eq_mul_inv]
  · have hn : ¬ atMin i l j := by unfold atMin; omega
    rw [ite_eq_right hn,hr,zpow_one]
    have hl : ‖t*(Y i/Y l)‖ < 1 := by rw [norm_mul,hu,mul_one]; exact hv
    exact ⟨hl.le,(red_eq_zero_iff hl.le).mpr hl⟩

private lemma initialTable.rows (h : initialTable X t U) (ht : t ≠ 0) (hv : ‖t‖ < 1)
    (ho : edgeRows X) : rowsAtMin U := by
  intro i l hil
  have he := h.ratios ht hv i l
  simp_rw [← show ∀ j, red (t ^ offset i l * (X i j / X l j)) =
      if atMin i l j then U i j / U l j else 0 from fun j => (he j).2,
    ← red_sum _ _ (fun j _ => (he j).1), ← mul_sum, ho i l hil, mul_zero, red_zero]

private lemma initialTable.face (h : initialTable X t U) (ht : t ≠ 0) (hv : ‖t‖ < 1)
    (hp : physical X) : face U := by
  refine ⟨fun i j => ?_,h.rows ht hv hp.2.1,h.flip.rows ht hv hp.2.2.1⟩
  rw [← (h i j).2]
  exact red_ne_zero_of_norm_eq_one (h i j).1


variable {H : Matrix (ZMod 7) (ZMod 7) ℂ}

private def represents (H : Matrix (ZMod 7) (ZMod 7) ℂ) (X : Table ℂ_[7]) : Prop :=
  ∃ (p q : Slot ≃ ZMod 7) (d e : Slot → ℂ_[7]), (∀ i, d i ≠ 0) ∧ (∀ i, e i ≠ 0) ∧
    ∀ i j, X i j = d i * ι (H (p i) (q j)) * e j

private def realized (H : Matrix (ZMod 7) (ZMod 7) ℂ) (U : Table k7) : Prop :=
  ∃ (t : ℂ_[7]) (X : Table ℂ_[7]), t ≠ 0 ∧ ‖t‖ < 1 ∧ represents H X ∧ initialTable X t U

private lemma represents.flip (hr : represents H X) : represents Hᵀ (_root_.flip X) := by
  obtain ⟨p,q,d,e,hd,he,heq⟩ := hr
  exact ⟨q,p,e,d,he,hd,fun i j => by rw [_root_.flip,heq,transpose_apply]; ring⟩

private lemma represents.rows (hr : represents H X) (h : CHad H) : edgeRows X := by
  obtain ⟨p,q,d,e,hd,he,heq⟩ := hr
  intro i l hil
  have hs : ∑ j, ι (H (p i) (q j) / H (p l) (q j)) = 0 := by
    rw [Equiv.sum_comp q (fun j => ι (H (p i) j / H (p l) j)),← map_sum,
      h.row_orth,ite_eq_right (p.injective.ne hil), map_zero]
  rw [← mul_zero (d i / d l),← hs, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [heq,heq,mul_div_mul_right _ _ (he j),map_div₀,div_mul_div_comm]

private lemma five_impossible (x : Slot → ℂ) (h : ∀ j, ‖x j‖ = 1) (hs : ∑ j, x j = 0)
    (he : ∀ j, j ≠ G 0 → j ≠ G 1 → x j = x (G 2)) : False := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fin.sum_univ_three,Fin.sum_univ_two,
    Fin.sum_univ_two] at hs
  have e : x (G 0) + x (G 1) = -(5:ℂ)*x (G 2) := by
    rw [he (A 0) (by decide) (by decide),he (A 1) (by decide) (by decide),
        he (D 0) (by decide) (by decide),he (D 1) (by decide) (by decide)] at hs
    linear_combination hs
  have hle := norm_add_le (x (G 0)) (x (G 1))
  rw [e, norm_mul, norm_neg,h,h,h] at hle
  norm_num at hle

private lemma represents.physical (hr : represents H X) (h : CHad H) : physical X := by
  refine ⟨?_,hr.rows h,hr.flip.rows h.transpose,?_⟩
  · obtain ⟨p,q,d,e,hd,he,heq⟩ := hr
    intro i j
    rw [heq]
    exact mul_ne_zero (mul_ne_zero (hd _) (phase_ne h _ _)) (he _)
  intro i l hil c hc
  obtain ⟨p,q,d,e,hd,he,heq⟩ := hr
  let x (j : Slot) := H (p i) (q j)/H (p l) (q j)
  have hn (j) : ‖x j‖ = 1 := by simp [x, h.norm_one]
  have hs : ∑ j, x j = 0 :=
    (Equiv.sum_comp q (fun j => H (p i) j / H (p l) j)).trans
      ((h.row_orth _ _).trans (ite_eq_right (p.injective.ne hil)))
  have h' (j) (h0 : j ≠ G 0) (h1 : j ≠ G 1) : ι (x j) = c * d l / d i := by
    have eq := hc j h0 h1
    rw [heq,heq,← mul_assoc] at eq
    have eq' := mul_right_cancel₀ (he j) eq
    rw [show x j = H (p i) (q j)/H (p l) (q j) from rfl,map_div₀]
    field_simp [hd,phase_ne h]
    linear_combination eq'
  exact five_impossible x hn hs fun j h0 h1 => ι.injective
    ((h' j h0 h1).trans (h' (G 2) (by decide) (by decide)).symm)

private lemma realized.face (hr : realized H U) (h : CHad H) : face U := by
  obtain ⟨t,X,ht,hv,hX,hi⟩ := hr
  exact hi.face ht hv (hX.physical h)

private lemma represents.scale (hr : represents H X) {r c : Slot → ℂ_[7]}
    (hd : ∀ i, r i ≠ 0) (he : ∀ j, c j ≠ 0) :
    represents H (fun i j => r i * X i j * c j) := by
  obtain ⟨p,q,d,e,h1,h2,hx⟩ := hr
  refine ⟨p,q,fun i => r i * d i,fun j => c j * e j,
    fun _ => mul_ne_zero (hd _) (h1 _),fun _ => mul_ne_zero (he _) (h2 _),?_⟩
  intro i j
  dsimp only
  rw [hx]
  ring

private lemma red_lifts {r : Slot → k7} (hr : ∀ i, r i ≠ 0) :
    ∃ d : Slot → ℂ_[7], (∀ i, ‖d i‖ = 1) ∧ (∀ i, red (d i) = r i) := by
  choose d hd he using fun i => red_surjective (r i)
  exact ⟨d,fun i => (hd i).eq_or_lt.resolve_right (fun h =>
    hr i ((he i).symm.trans ((red_eq_zero_iff (hd i)).mpr h))),he⟩

private lemma realized.scale (hu : realized H U) {r c : Slot → k7} (hr : ∀ i, r i ≠ 0)
    (hc : ∀ j, c j ≠ 0) : realized H (fun i j => r i * U i j * c j) := by
  obtain ⟨t,X,ht,hv,hX,hi⟩ := hu
  obtain ⟨d,hd,hd'⟩ := red_lifts hr
  obtain ⟨e,he,he'⟩ := red_lifts hc
  refine ⟨t,_,ht,hv,hX.scale (r := d) (c := e) (fun i => norm_ne_zero_iff.mp ((hd i).trans_ne
    one_ne_zero)) (fun j => norm_ne_zero_iff.mp ((he j).trans_ne one_ne_zero)),?_⟩
  intro i j
  have h0 := (hi i j).1
  have h1 : ‖d i*(X i j/t^exponent i j)‖ = 1 := by rw [norm_mul,hd,h0,one_mul]
  dsimp only
  rw [show d i*X i j*e j/t^exponent i j = d i*(X i j/t^exponent i j)*e j by ring,
    red_mul h1.le (he j).le, red_mul (hd i).le h0.le, norm_mul,h1,he,hd',he',(hi i j).2,one_mul]
  exact ⟨rfl,rfl⟩

private lemma realized.permute (hu : realized H U) (p q : Equiv.Perm Slot)
    (hpq : ∀ i j, exponent (p i) (q j) = exponent i j) :
    realized H (fun i j => U (p i) (q j)) := by
  obtain ⟨t,X,ht,hv,⟨a,b,d,e,hd,he,heq⟩,hi⟩ := hu
  refine ⟨t,fun i j => X (p i) (q j),ht,hv,⟨p.trans a,q.trans b,d ∘ p,e ∘ q,fun _ => hd _,
    fun _ => he _,fun _ _ => heq _ _⟩,?_⟩
  intro i j
  rw [← hpq]
  exact hi _ _


private def switchAD : Equiv.Perm Slot := (Equiv.refl _).sumCongr (Equiv.sumComm _ _)

private lemma realized.inverse (hu : realized H U) :
    realized (invertEntries H) (fun i j => (U (switchAD i) (switchAD j))⁻¹) := by
  obtain ⟨t,X,ht,hv,⟨p,q,d,e,hd,he,hx⟩,hi⟩ := hu
  let s := switchAD
  refine ⟨t,fun i j => (X (s i) (s j))⁻¹,ht,hv,⟨s.trans p,s.trans q,fun i => (d (s i))⁻¹,
    fun j => (e (s j))⁻¹,fun i => inv_ne_zero (hd _),fun j => inv_ne_zero (he _),?_⟩,?_⟩
  · intro i j
    simp [invertEntries,hx]
    ring
  intro i j
  have he' : exponent (s i) (s j) = -exponent i j := by revert i j; decide
  have heq : (X (s i) (s j))⁻¹ / t^exponent i j =
      (X (s i) (s j) / t^exponent (s i) (s j))⁻¹ := by
    rw [he',_root_.zpow_neg]
    simp only [div_eq_mul_inv,mul_inv,inv_inv]
  dsimp only
  rw [heq,red_inv (hi _ _).1,norm_inv,(hi _ _).1,(hi _ _).2,inv_one]
  exact ⟨rfl,rfl⟩

private def permSlots (p : Equiv.Perm (Fin 3)) (q r : Equiv.Perm (Fin 2)) :
    Equiv.Perm Slot := p.sumCongr (q.sumCongr r)

private lemma permExponent (p p' : Equiv.Perm (Fin 3)) (q r q' r' : Equiv.Perm (Fin 2))
    (i j : Slot) :
    exponent (permSlots p q r i) (permSlots p' q' r' j) = exponent i j := by
  rcases i with _|(_|_) <;> rcases j with _|(_|_) <;> rfl


private lemma flat_pattern (i j : Slot) :
    petrescuPattern (flatIndex i) (flatIndex j) = (exponent i j : ℝ) := by
  have ha : ∀ a : Slot, (flatIndex a = 3 ∨ flatIndex a = 4) ↔ level a = 2 := by decide
  have hd : ∀ a : Slot, (flatIndex a = 5 ∨ flatIndex a = 6) ↔ level a = 0 := by decide
  unfold petrescuPattern
  simp only [ha,hd]
  rcases i with _|(_|_) <;> rcases j with _|(_|_) <;> norm_num [level,exponent]

private def basedFace (U : Table k7) : Prop := (∀ i, U i (G 0) = 1) ∧ (∀ j, U (G 0) j = 1)

private lemma val_exp (_ht : t ≠ 0) (i j : Slot) :
    val (t ^ exponent i j) = val t * (exponent i j : ℝ) := by
  rcases i with _|(_|_) <;> rcases j with _|(_|_) <;>
    simp [exponent,val_one,val_inv]

private lemma pattern_face (h : CHad H) (hpat : hasPattern H) :
    ∃ U, realized H U ∧ basedFace U := by
  obtain ⟨σ,τ,α,β,d,hd,he⟩ := hpat
  let p : Slot ≃ ZMod 7 := flatIndex.trans σ.symm
  let q : Slot ≃ ZMod 7 := flatIndex.trans τ.symm
  let W (i j : Slot) := ι (H (p i) (q j))
  have hw (i j) : W i j ≠ 0 := phase_ne h _ _
  have hv (i j) : val (W i j) = α (p i) + β (q j) + d * (exponent i j : ℝ) := by
    change wt H (p i) (q j) = _
    rw [he]
    have hp : σ (p i) = flatIndex i := σ.apply_symm_apply _
    have hq : τ (q j) = flatIndex j := τ.apply_symm_apply _
    rw [hp,hq,flat_pattern]
  let z := G 0
  let X (i j : Slot) := (W i z)⁻¹ * W i j * (W z z / W z j)
  have hx (i j) : X i j ≠ 0 := mul_ne_zero (mul_ne_zero (inv_ne_zero (hw _ _)) (hw _ _))
    (div_ne_zero (hw _ _) (hw _ _))
  have he' (i : Slot) : exponent i z = 0 := by rcases i with _|(_|_) <;> rfl
  have hxv (i j) : val (X i j) = d * (exponent i j : ℝ) := by
    rw [show X i j = (W i z)⁻¹ * W i j * (W z z / W z j) from rfl,
      val_mul (mul_ne_zero (inv_ne_zero (hw _ _)) (hw _ _)) (div_ne_zero (hw _ _) (hw _ _)),
      val_mul (inv_ne_zero (hw _ _)) (hw _ _),val_inv,val_div (hw _ _) (hw _ _),
      hv,hv,hv,hv,he',he',exponent_comm z j,he']
    push_cast
    ring
  let t := X (A 0) (A 0)
  have ht : t ≠ 0 := hx _ _
  have ht' : val t = d := by rw [show t = X (A 0) (A 0) from rfl,hxv]; simp [exponent]
  let U i j := red (X i j / t^exponent i j)
  refine ⟨U,⟨t,X,ht,(val_pos_iff ht).mp (ht'.symm ▸ hd),⟨p,q,fun i => (W i z)⁻¹,
    fun j => W z z / W z j,fun _ => inv_ne_zero (hw _ _),fun _ =>
      div_ne_zero (hw _ _) (hw _ _),fun _ _ => rfl⟩,?_⟩,?_,?_⟩
  · intro i j
    refine ⟨(val_eq_zero_iff (div_ne_zero (hx i j) (zpow_ne_zero _ ht))).mp ?_,rfl⟩
    rw [val_div (hx _ _) (zpow_ne_zero _ ht),val_exp ht,ht',hxv,sub_self]
  · intro i
    change red (X i z / t^exponent i z) = 1
    rw [he',zpow_zero,div_one,show X i z = 1 by unfold X; field_simp [hw],red_one]
  · intro j
    change red (X z j / t^exponent z j) = 1
    rw [exponent_comm,he',zpow_zero,div_one,show X z j = 1 by unfold X; field_simp [hw],red_one]

private lemma face.transpose (h : face U) : face (flip U) :=
  ⟨fun i j => h.1 j i,h.2.2,h.2.1⟩

private lemma ga (h : face U) (i : Fin 3) (a : Fin 2) :
    U (G i) (A 0) / U (A a) (A 0) + U (G i) (A 1) / U (A a) (A 1) = 0 := by
  have e := h.2.1 (G i) (A a) (by simp [G,A])
  simpa [Fintype.sum_sum_type, Fin.sum_univ_two, atMin,offset,exponent,level,G,A] using e

private lemma dg (h : face U) (a : Fin 2) (i : Fin 3) :
    U (D a) (D 0) / U (G i) (D 0) + U (D a) (D 1) / U (G i) (D 1) = 0 := by
  have e := h.2.1 (D a) (G i) (by simp [G,D])
  simpa [Fintype.sum_sum_type, Fin.sum_univ_two, atMin,offset,exponent,level,G,D] using e

private lemma ag (h : face U) (a : Fin 2) (i : Fin 3) :
    (∑ j, U (A a) (G j) / U (G i) (G j)) +
      (U (A a) (D 0)/U (G i) (D 0) + U (A a) (D 1)/U (G i) (D 1)) = 0 := by
  have e := h.2.1 (A a) (G i) (by simp [G,A])
  simpa [Fintype.sum_sum_type, Fin.sum_univ_two, atMin,offset,exponent,level,G,A,D] using e

private lemma pos_neg {a b : k7} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : 1/a + 1/b = 0) : b = -a := by
  field_simp at h
  rw [mul_zero] at h
  exact eq_neg_of_add_eq_zero_left h

private def parallelGD (U : Table k7) : Prop :=
  (∀ i, U (G i) (A 1) = U (G i) (A 0)) ∧
  (∀ i, U (G i) (D 1) = U (G i) (D 0)) ∧
  (∀ a, U (A a) (A 1) = -U (A a) (A 0)) ∧
  (∀ a, U (D a) (D 1) = -U (D a) (D 0))

private lemma two_blocks (h : face U) (h0 : basedFace U) : parallelGD U := by
  have ha (a) : U (A a) (A 1) = -U (A a) (A 0) := by
    apply pos_neg (h.1 _ _) (h.1 _ _)
    simpa only [h0.2] using ga h 0 a
  have hd (a) : U (D a) (D 1) = -U (D a) (D 0) := by
    have e := dg h a 0
    rw [h0.2,h0.2,div_one,div_one] at e
    exact eq_neg_of_add_eq_zero_right e
  refine ⟨fun i => ?_, fun i => ?_,ha,hd⟩
  · have e := ga h i 0
    rw [ha, div_neg, ← sub_eq_add_neg, ← sub_div] at e
    exact (sub_eq_zero.mp ((div_eq_zero_iff.mp e).resolve_right (h.1 _ _))).symm
  · have e := dg h 0 i
    rw [hd, neg_div, ← sub_eq_add_neg, sub_eq_zero] at e
    simp only [div_eq_mul_inv] at e
    exact (inv_injective (mul_left_cancel₀ (h.1 _ _) e)).symm

private def aligned (U : Table k7) : Prop :=
  (∀ i j, U (G i) (A j) = U (G i) (A 0)) ∧
  (∀ i j, U (G i) (D j) = 1) ∧
  (∀ a, U (A a) (A 1) = -U (A a) (A 0)) ∧
  (∀ a, U (D a) (D 1) = -U (D a) (D 0))

private noncomputable def normalizeGD (U : Table k7) : Slot → k7
  | .inl i => (U (G i) (D 0))⁻¹
  | .inr _ => 1

private lemma normalizeGD_ne (h : face U) (i) : normalizeGD U i ≠ 0 := by
  rcases i with i|i
  · exact inv_ne_zero (h.1 _ _)
  · exact one_ne_zero

private lemma set_GD (h : face U) (hu : parallelGD U) (r c : Slot → k7)
    (hr : ∀ i, r (G i) = normalizeGD U (G i))
    (hc : ∀ a, c (A a) = 1) (hc' : ∀ a, c (D a) = 1) :
    aligned (fun i j => r i * U i j * c j) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i j
    fin_cases j
    · rfl
    · simp only [Fin.reduceFinMk,hu.1,hc]
  · intro i j
    have e : U (G i) (D j) = U (G i) (D 0) := by fin_cases j; rfl; exact hu.2.1 _
    dsimp only
    rw [hr,e,hc',mul_one]
    exact inv_mul_cancel₀ (h.1 _ _)
  · intro a
    simp only [hu.2.2.1,hc,mul_neg,mul_one]
  · intro a
    simp only [hu.2.2.2,hc',mul_neg,mul_one]

private lemma align_face (h : CHad H) (hp : hasPattern H) :
    ∃ V, realized H V ∧ aligned V ∧ aligned (flip V) := by
  obtain ⟨U,hu,hb⟩ := pattern_face h hp
  have hf := hu.face h
  have h1 := two_blocks hf hb
  have h2 := two_blocks hf.transpose ⟨hb.2,hb.1⟩
  refine ⟨_,hu.scale (normalizeGD_ne hf) (normalizeGD_ne hf.transpose),
    set_GD hf h1 _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl),?_⟩
  convert set_GD hf.transpose h2 (normalizeGD (flip U)) (normalizeGD U)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) using 1
  funext i j
  simp only [flip]
  ring


private lemma normalize_pair {a b c d : k7} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) (hs : a+b = c+d) (he : a/c+b/d = -1) (hf : c/a+d/b = -1) :
    ∃ u : k7, u ≠ 0 ∧ ((u*a = 2 ∧ u*b = 4 ∧ u*c = 4 ∧ u*d = 2) ∨
      (u*a = 4 ∧ u*b = 2 ∧ u*c = 2 ∧ u*d = 4)) := by
  field_simp at he hf
  have e : a*b = c*d := by grind only
  have h : a = d := by
    have ht : (a-c)*(a-d) = 0 := by linear_combination -e + a*hs
    rcases mul_eq_zero.mp ht with h|h
    · have h1 := sub_eq_zero.mp h
      have h2 : b = d := by grind only
      subst c d
      grind only
    exact sub_eq_zero.mp h
  have h' : b = c := by grind only
  subst d c
  have h2 : (b-2*a)*(b-4*a) = 0 := by grind only
  rcases mul_eq_zero.mp h2 with h2 | h2
  · refine ⟨2/a,div_ne_zero (by grind only) ha,Or.inl ?_⟩
    rw [sub_eq_zero.mp h2,div_mul_cancel₀ _ ha,← mul_assoc, mul_right_comm,div_mul_cancel₀ _ ha]
    grind only
  · refine ⟨4/a,div_ne_zero (by grind only) ha,Or.inr ?_⟩
    rw [sub_eq_zero.mp h2,div_mul_cancel₀ _ ha,← mul_assoc, mul_right_comm,div_mul_cancel₀ _ ha]
    grind only

private lemma aa (h : face U) (hr : aligned (flip U)) (a b : Fin 2) (hab : a ≠ b) :
    U (A a) (D 0)/U (A b) (D 0) + U (A a) (D 1)/U (A b) (D 1) = -1 := by
  have hg (i) : U (A a) (G i) / U (A b) (G i) = 1 := by
    have he (c) : U (A c) (G i) = U (A 0) (G i) := hr.1 i c
    rw [he a,he b,div_self (h.1 _ _)]
  have hm (j) : U (A a) (A j) / U (A b) (A j) = -1 := by
    have he : U (A 1) (A j) = -U (A 0) (A j) := hr.2.2.1 j
    fin_cases a <;> fin_cases b <;> simp [he,h.1] at hab ⊢
  have e := h.2.1 (A a) (A b) (by simp [A,hab])
  have e' : (∑ i, U (A a) (G i) / U (A b) (G i)) +
      ((∑ i, U (A a) (A i) / U (A b) (A i)) +
      (U (A a) (D 0)/U (A b) (D 0) + U (A a) (D 1)/U (A b) (D 1))) = 0 := by
    simpa [Fintype.sum_sum_type,Fin.sum_univ_two,atMin,offset,exponent,level,G,A,D] using e
  simp only [hg,hm,Fin.sum_univ_three, Fin.sum_univ_two] at e'
  linear_combination e'

private noncomputable def nBlock (a b : Fin 2) : k7 := if a = b then 2 else 4

private lemma n_normal (h : face U) (hr : aligned U) (hc : aligned (flip U)) :
    ∃ (s : k7) (p : Equiv.Perm (Fin 2)), s ≠ 0 ∧
    ∀ a b, s * U (A a) (D (p b)) = nBlock a b := by
  have he (a) : (∑ j,U (A 0) (G j) / U (G 0) (G j)) +
      (U (A a) (D 0) + U (A a) (D 1)) = 0 := by
    have hg (i) : U (A a) (G i) = U (A 0) (G i) := hc.1 i a
    simpa only [hg,hr.2.1,div_one] using ag h a 0
  have hs := add_left_cancel ((he 0).trans (he 1).symm)
  obtain ⟨s,hn,⟨h₁,h₂,h₃,h₄⟩|⟨h₁,h₂,h₃,h₄⟩⟩ :=
    normalize_pair (h.1 _ _) (h.1 _ _) (h.1 _ _) (h.1 _ _) hs
      (aa h hc 0 1 (by decide)) (aa h hc 1 0 (by decide))
  · refine ⟨s,Equiv.refl _,hn,?_⟩
    intro i j
    fin_cases i <;> fin_cases j
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄
  · refine ⟨s,Equiv.swap 0 1,hn,?_⟩
    intro i j
    fin_cases i <;> fin_cases j
    · exact h₂
    · exact h₁
    · exact h₄
    · exact h₃


private noncomputable def signPair (x : k7) (a b : Fin 2) := if a = b then x else -x

private noncomputable def panel (h k : Three) (M : Block) (x y : k7) : Table k7
  | .inl i, .inl j => M i j
  | .inl i, .inr (.inl _) => h i
  | .inl _, .inr (.inr _) => 1
  | .inr (.inl _), .inl j => k j
  | .inr (.inl a), .inr (.inl b) => signPair x a b
  | .inr (.inl a), .inr (.inr b) => nBlock a b
  | .inr (.inr _), .inl _ => 1
  | .inr (.inr a), .inr (.inl b) => nBlock a b
  | .inr (.inr a), .inr (.inr b) => signPair y a b

private lemma panel_flip (h k : Three) (M : Block) (x y : k7) :
    flip (panel h k M x y) = panel k h Mᵀ x y := by
  funext i j
  rcases i with _|(_|_) <;> rcases j with _|(_|_) <;>
    simp [flip,panel,signPair,nBlock,eq_comm]

private lemma sign_square (U : Fin 2 → Fin 2 → k7) (hr : ∀ a, U a 1 = -U a 0)
    (hc : ∀ b, U 1 b = -U 0 b) (s : k7) (p q : Equiv.Perm (Fin 2)) (a b : Fin 2) :
    s*U (p a) (q b) = signPair (s*U (p 0) (q 0)) a b := by
  have hx (i j : Fin 2) (h : i ≠ j) (k) : U j k = -U i k := by
    fin_cases i <;> fin_cases j <;> simp [hc] at h ⊢
  have hy (i j : Fin 2) (h : i ≠ j) (k) : U k j = -U k i := by
    fin_cases i <;> fin_cases j <;> simp [hr] at h ⊢
  have he := hx _ _ (p.injective.ne (by decide : (0:Fin 2) ≠ 1))
  have he' := hy _ _ (q.injective.ne (by decide : (0:Fin 2) ≠ 1))
  fin_cases a <;> fin_cases b <;> simp [he,he',signPair]

private noncomputable def scaleA (x : k7) : Slot → k7
  | .inr (.inl _) => x
  | _ => 1

private lemma scaleA_ne {x : k7} (hx : x ≠ 0) (i : Slot) : scaleA x i ≠ 0 := by
  rcases i with _|(_|_) <;> simp [scaleA,hx]

private lemma realize_panel (h : CHad H) (hp : hasPattern H) :
    ∃ a b M x y, realized H (panel a b M x y) := by
  obtain ⟨U,hu,hr,hc⟩ := align_face h hp
  have hf := hu.face h
  obtain ⟨s,q,hs,hq⟩ := n_normal hf hr hc
  obtain ⟨t,p,ht,hp⟩ := n_normal hf.transpose hc hr
  have hp' (a b) : t * U (D (p a)) (A b) = nBlock a b :=
    (hp b a).trans (by simp [nBlock,eq_comm])
  let e : Equiv.Perm (Fin 3) := Equiv.refl _
  let f : Equiv.Perm (Fin 2) := Equiv.refl _
  have he := (hu.permute (permSlots e f p) (permSlots e f q) (permExponent _ _ _ _ _ _)).scale
    (scaleA_ne hs) (scaleA_ne ht)
  let a (i) := U (G i) (A 0)*t
  let b (j) := s*U (A 0) (G j)
  let M : Block := Matrix.of fun i j => U (G i) (G j)
  let x := (s*t)*U (A 0) (A 0)
  let y := 1*U (D (p 0)) (D (q 0))
  refine ⟨a,b,M,x,y,?_⟩
  convert he using 1
  funext i j
  rcases i with i|(i|i) <;> rcases j with j|(j|j)
  · change U (G i) (G j) = 1 * U (G i) (G j) * 1
    rw [one_mul,mul_one]
  · change U (G i) (A 0)*t = 1 * U (G i) (A j) * t
    rw [hr.1 i j,one_mul]
  · change 1 = 1 * U (G i) (D (q j)) * 1
    rw [hr.2.1,one_mul,mul_one]
  · change s * U (A 0) (G j) = s * U (A i) (G j) * 1
    rw [show U (A i) (G j) = U (A 0) (G j) from hc.1 _ _,mul_one]
  · have hx := sign_square (fun a b => U (A a) (A b)) hr.2.2.1 hc.2.2.1 (s*t) f f i j
    change signPair x i j = s * U (A i) (A j) * t
    exact hx.symm.trans (mul_right_comm _ _ _)
  · change nBlock i j = s * U (A i) (D (q j)) * 1
    rw [hq,mul_one]
  · change 1 = 1 * U (D (p i)) (G j) * 1
    rw [show U (D (p i)) (G j) = 1 from hc.2.1 _ _,one_mul,mul_one]
  · change nBlock i j = 1 * U (D (p i)) (A j) * t
    rw [one_mul,mul_comm,hp']
  · have hy := sign_square (fun a b => U (D a) (D b)) hr.2.2.2 hc.2.2.2 1 p q i j
    change signPair y i j = 1 * U (D (p i)) (D (q j)) * 1
    rw [mul_one]
    exact hy.symm


variable {a b : Three} {M : Block} {x y : k7}

private noncomputable def dual (a b : Three) (M : Block) : Block :=
  Matrix.of fun i j => a i * b j / M i j

private lemma face_flip (h : face (panel a b M x y)) : face (panel b a Mᵀ x y) :=
  panel_flip _ _ _ _ _ ▸ h.transpose

private lemma face_nodes (h : face (panel a b M x y)) : nodes b := by
  refine ⟨fun i => h.1 (A 0) (G i),?_⟩
  have e := h.2.1 (A 0) (D 0) (by decide)
  simpa [Fintype.sum_sum_type,atMin,offset,exponent,level,G,A,D,panel] using e

private lemma face_nonzero (h : face (panel a b M x y)) (i j) : M i j ≠ 0 :=
  h.1 (G i) (G j)

private lemma face_row (h : face (panel a b M x y)) (i) : ∑ j, M i j = a i := by
  have e := h.2.1 (G i) (D 0) (by simp [G,D])
  have e' : (∑ j, M i j) + (a i / 2 + a i / 4) = 0 := by
    simpa [Fintype.sum_sum_type,Fin.sum_univ_two,atMin,offset,exponent,level,G,A,D,panel,nBlock]
      using e
  grind only

private lemma face_inv_row (h : face (panel a b M x y)) (i) :
    ∑ j, b j / M i j = 1 := by
  have e := ag h 0 i
  have e' : (∑ j, b j / M i j) + (2+4) = 0 := by
    simpa [A,D,G,panel,nBlock] using e
  grind only

private lemma dual_row (h : face (panel a b M x y)) (i) : ∑ j, dual a b M i j = a i := by
  simp only [dual,Matrix.of_apply,mul_div_assoc,← mul_sum,face_inv_row h,mul_one]

private lemma dual_transpose : (dual a b M)ᵀ = dual b a Mᵀ := by
  ext i j
  simp [dual,mul_comm]

private lemma face_xy (h : face (panel a b M x y)) : x*y = 1 := by
  have e := h.2.1 (D 0) (A 0) (by decide)
  have he : 2/x + 4/(-x) + (y/2 + (-y)/4) = 0 := by
    simpa [Fintype.sum_sum_type,Fin.sum_univ_two,atMin,offset,exponent,level,G,A,D,panel,nBlock,
      signPair] using e
  have hx : x ≠ 0 := h.1 (A 0) (A 0)
  field_simp at he
  grind only

private lemma face_gram (h : face (panel a b M x y)) : gramCore a b M (dual a b M) := by
  intro i l
  have ha := (face_nodes (face_flip h)).1
  have hb := (face_nodes h).1
  have he : ∑ j, M i j / M l j = -2 - 2*(a i/a l) := by
    by_cases hil : i = l
    · subst l
      simp [face_nonzero h,ha]
      grind only
    have e := h.2.1 (G i) (G l) (by simp [G,hil])
    have e' : (∑ j, M i j/M l j) + (2*(a i/a l) + 2) = 0 := by
      simpa [Fintype.sum_sum_type,Fin.sum_univ_two,atMin,offset,exponent,level,G,A,D,panel]
        using e
    linear_combination e'
  calc
    _ = a l * ∑ j, M i j / M l j := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [dual, Matrix.of_apply]
      field_simp [hb,face_nonzero h]
    _ = _ := by rw [he,mul_sub,mul_left_comm (a l) 2,mul_div_cancel₀ _ (ha l)];ring

private lemma face_core (h : face (panel a b M x y)) : core a b M (dual a b M) := by
  have ht := face_flip h
  refine ⟨face_nodes ht,face_nodes h,fun i j => ?_,face_row h,face_row ht,dual_row h,?_,
    face_gram h,?_⟩
  · exact mul_div_cancel₀ _ (face_nonzero h _ _)
  · intro j
    simpa [dual, mul_comm] using dual_row ht j
  · rw [dual_transpose]
    exact face_gram ht


private lemma panel_permute (hr : realized H (panel a b M x y)) (p q : Equiv.Perm (Fin 3)) :
    realized H (panel (a ∘ p) (b ∘ q) (M.submatrix p q) x y) := by
  let e : Equiv.Perm (Fin 2) := Equiv.refl _
  convert hr.permute (permSlots p e e) (permSlots q e e) (permExponent _ _ _ _ _ _) using 1
  funext i j
  rcases i with _|(_|_) <;> rcases j with _|(_|_) <;> rfl

private noncomputable def scaleGA (r : k7) : Slot → k7
  | .inr (.inr _) => 1
  | _ => r

private noncomputable def scaleD (r : k7) : Slot → k7
  | .inr (.inr _) => r
  | _ => 1

private lemma panel_scale (hr : realized H (panel a b M x y)) {r : k7} (hn : r ≠ 0) :
    realized H (panel (r • a) (r • b) (r • M) (r*x) (r⁻¹*y)) := by
  have hd (i) : scaleGA r i ≠ 0 := by rcases i with _|(_|_) <;> simp [scaleGA,hn]
  have he (i) : scaleD r⁻¹ i ≠ 0 := by rcases i with _|(_|_) <;> simp [scaleD,hn]
  convert hr.scale hd he using 1
  funext i j
  rcases i with _|(_|_) <;> rcases j with _|(_|_) <;>
    simp [panel,scaleGA,scaleD,signPair,hn,mul_comm]

private noncomputable def scaleG (a : Three) : Slot → k7
  | .inl i => a i
  | _ => 1

private lemma panel_inverse (h : CHad H) (hr : realized H (panel a b M x y)) :
    realized (invertEntries H) (panel a b (dual a b M) y⁻¹ x⁻¹) := by
  have hf := hr.face h
  have ha := (face_nodes (face_flip hf)).1
  have hb := (face_nodes hf).1
  have hd (i) : scaleG a i ≠ 0 := by rcases i with _|_ <;> simp [scaleG,ha]
  have he (i) : scaleG b i ≠ 0 := by rcases i with _|_ <;> simp [scaleG,hb]
  let f := Equiv.swap (0 : Fin 2) 1
  let p := permSlots (Equiv.refl _) (Equiv.refl _) f
  have hn (i j : Fin 2) : (nBlock i (f j))⁻¹ = nBlock i j := by
    fin_cases i <;> fin_cases j <;> simp [nBlock,f] <;> grind only
  have hn' (i j : Fin 2) : (nBlock (f i) j)⁻¹ = nBlock i j := by
    simpa only [nBlock,eq_comm] using hn j i
  have hs (i j : Fin 2) : signPair x (f i) (f j) = signPair x i j := by simp [signPair]
  convert (hr.inverse.permute p p (permExponent _ _ _ _ _ _)).scale hd he using 1
  funext i j
  rcases i with i|(i|i) <;> rcases j with j|(j|j)
  · change a i * b j / M i j = a i * (M i j)⁻¹ * b j
    rw [div_eq_mul_inv,mul_right_comm]
  · change a i = a i * (1 : k7)⁻¹ * 1
    simp
  · change (1:k7) = a i * (a i)⁻¹ * 1
    simp [ha]
  · change b j = 1 * (1:k7)⁻¹ * b j
    simp
  · change signPair y⁻¹ i j = 1 * (signPair y i j)⁻¹ * 1
    by_cases h : i = j <;> simp [signPair,h]
  · change nBlock i j = 1 * (nBlock i (f j))⁻¹ * 1
    rw [hn,one_mul,mul_one]
  · change (1:k7) = 1 * (b j)⁻¹ * b j
    simp [hb]
  · change nBlock i j = 1 * (nBlock (f i) j)⁻¹ * 1
    rw [hn',one_mul,mul_one]
  · change signPair x⁻¹ i j = 1 * (signPair x (f i) (f j))⁻¹ * 1
    rw [hs]
    by_cases h : i = j <;> simp [signPair,h]


private def swapG : Equiv.Perm Slot := permSlots (Equiv.swap 0 1) (Equiv.refl _) (Equiv.refl _)

private def switched {K : Type} (X : Table K) : Table K := fun i j => X (swapG i) (swapG j)

private lemma switch_twice (i : Slot) : swapG (swapG i) = i := by revert i; decide

private lemma switch_other (j : Slot) (h0 : j ≠ G 0) (h1 : j ≠ G 1) : swapG j = j := by
  revert j
  decide

private lemma switch_exponent (i j : Slot) : exponent (swapG i) (swapG j) = exponent i j :=
  permExponent _ _ _ _ _ _ i j

private lemma edgeRows.switch (h : edgeRows X) : edgeRows (switched X) := by
  intro i l hil
  exact (Equiv.sum_comp swapG (fun j => X (swapG i) j / X (swapG l) j)).trans
    (h _ _ (swapG.injective.ne hil))

private def differentials (U V : Table k7) : Prop :=
  ∀ i l, i ≠ l → ∑ j, (if atMin i l j then (U i j / U l j)*(V i j-V l j) else 0) = 0

private lemma differential_rows (hi : initialTable X t U) (ht : t ≠ 0) (hv : ‖t‖ < 1)
    (hn : ∀ i j, X i j ≠ 0) (ho : edgeRows X) {m : ℂ_[7]} (hm : m ≠ 0) (hm1 : ‖m‖ < 1)
    {V : Table ℂ_[7]} (hb : ∀ i j, ‖V i j‖ ≤ 1)
    (he : ∀ i j, switched X i j / X i j = 1 + m*V i j) :
    differentials U (fun i j => red (V i j)) := by
  intro i l hil
  let f (j) := t^offset i l * (X i j / X l j)
  let r (j) := switched X l j / X l j
  have hr0 (j) : ‖r j - 1‖ < 1 := by
    rw [show r j = _ from he l j,add_sub_cancel_left,norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (hb _ _)) hm1
  have hr (j) : ‖r j‖ = 1 := by
    have hl := IsUltrametricDist.norm_add_le_max (r j-1) 1
    rw [sub_add_cancel,norm_one,max_eq_right (hr0 j).le] at hl
    have hr' : red (r j) = 1 :=
      ((red_eq_red_iff hl (by simp : ‖(1:ℂ_[7])‖ ≤ 1)).mpr (hr0 j)).trans red_one
    exact hl.eq_or_lt.resolve_right fun h => one_ne_zero (hr'.symm.trans ((red_eq_zero_iff hl).mpr h))
  have hv' (j) : ‖V i j - V l j‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hb _ _) (by rw [norm_neg]; exact hb _ _))
  have hr' (j) : red (r j) = 1 :=
    ((red_eq_red_iff (hr j).le (by simp : ‖(1:ℂ_[7])‖ ≤ 1)).mpr (hr0 j)).trans red_one
  have hf (j) : ‖f j‖ ≤ 1 := (hi.ratios ht hv _ _ j).1
  have hg (j) : ‖(V i j-V l j) * (r j)⁻¹‖ ≤ 1 := by
    rw [norm_mul,norm_inv,hr,inv_one,mul_one]
    exact hv' _
  have hx : ∑ j, f j * ((V i j - V l j)*(r j)⁻¹) = 0 := by
    apply mul_left_cancel₀ hm
    rw [mul_zero, mul_sum]
    calc
      _ = t^offset i l * ((∑ j, switched X i j / switched X l j) - (∑ j, X i j / X l j)) := by
        rw [← sum_sub_distrib,mul_sum]
        refine sum_congr rfl fun j _ => ?_
        have hd := congrArg₂ (· - ·) (he i j) (he l j)
        have hx : m*(V i j - V l j) = switched X i j / X i j - r j := by
          unfold r
          linear_combination -hd
        have heq : switched X l j ≠ 0 := hn _ _
        rw [show m * (f j * ((V i j - V l j)*(r j)⁻¹)) =
          f j * (m*(V i j - V l j)) * (r j)⁻¹ by ring,hx]
        unfold f r
        field_simp [hn]
      _ = 0 := by rw [ho.switch i l hil,ho i l hil,sub_self,mul_zero]
  have hx' := congrArg red hx
  rw [red_sum _ _ (by
    intro j _
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf j)).trans (hg j)), red_zero] at hx'
  refine Eq.trans ?_ hx'
  apply sum_congr rfl
  intro j _
  rw [red_mul (hf j) (hg j),red_mul (hv' j) (by rw [norm_inv,hr,inv_one]),
    red_sub (hb _ _) (hb _ _),red_inv (hr j),hr',inv_one,mul_one]
  unfold f
  rw [(hi.ratios ht hv _ _ _).2]
  split <;> simp


private def antisym (V : Table k7) : Prop :=
  (∀ i j, V (swapG i) (swapG j) = -V i j) ∧ V (G 0) (A 0) = 0 ∧ V (A 0) (G 0) = 0

private lemma small_quotient (hi : initialTable X t U) (ht : t ≠ 0) {i j k l}
    (he : exponent i j = exponent k l) (hu : U i j = U k l) :
    ‖X i j / X k l‖ = 1 ∧ red (X i j / X k l) = 1 := by
  have h1 := hi i j
  have h2 := hi k l
  rw [he] at h1
  rw [← div_div_div_cancel_right₀ (zpow_ne_zero (exponent k l) ht),norm_div,
    h1.1,h2.1,div_one,div_eq_mul_inv,red_mul h1.1.le (by rw [norm_inv,h2.1,inv_one]),
    red_inv h2.1,h1.2,hu,← h2.2,mul_inv_cancel₀ (red_ne_zero_of_norm_eq_one h2.1)]
  exact ⟨rfl,rfl⟩

private lemma fix_swap (h : CHad H) (hr : realized H U)
    (ha : U (G 0) (A 0) = U (G 1) (A 0))
    (hb : U (A 0) (G 0) = U (A 0) (G 1)) :
    ∃ t X, t ≠ 0 ∧ ‖t‖ < 1 ∧ physical X ∧ initialTable X t U ∧
      X (G 1) (A 0) = X (G 0) (A 0) ∧ X (A 0) (G 1) = X (A 0) (G 0) := by
  obtain ⟨t,X,ht,hv,hp,hi⟩ := hr
  let r (i) := if i = G 1 then X (G 0) (A 0) / X (G 1) (A 0) else 1
  let c (j) := if j = G 1 then X (A 0) (G 0) / X (A 0) (G 1) else 1
  have er (i) : ‖r i‖ = 1 ∧ red (r i) = 1 := by
    unfold r
    split
    · exact small_quotient hi ht rfl ha
    · exact ⟨norm_one,red_one⟩
  have ec (j) : ‖c j‖ = 1 ∧ red (c j) = 1 := by
    unfold c
    split
    · exact small_quotient hi ht rfl hb
    · exact ⟨norm_one,red_one⟩
  have h' := hp.scale (r := r) (c := c) (fun i => norm_ne_zero_iff.mp ((er i).1.trans_ne one_ne_zero))
    (fun j => norm_ne_zero_iff.mp ((ec j).1.trans_ne one_ne_zero))
  have hn := (hp.physical h).1
  refine ⟨t,_,ht,hv,h'.physical h,?_,?_,?_⟩
  · intro i j
    have hq := hi i j
    have h1 : ‖r i*(X i j/t^exponent i j)‖ = 1 := by rw [norm_mul,(er i).1,hq.1,one_mul]
    dsimp only
    rw [show r i*X i j*c j/t^exponent i j = r i*(X i j/t^exponent i j)*c j by ring,
      red_mul h1.le (ec j).1.le,red_mul (er i).1.le hq.1.le,norm_mul,h1,(ec j).1,(er i).2,
      (ec j).2,hq.2,one_mul,one_mul,mul_one]
    exact ⟨rfl,rfl⟩
  · simp [r,c,G,A,hn]
  · simp [r,c,G,A,mul_div_cancel₀,hn]

private lemma antisymmetric_error (h : CHad H) (hr : realized H U) (hs : switched U = U)
    (ha : U (G 0) (A 0) = U (G 1) (A 0))
    (hb : U (A 0) (G 0) = U (A 0) (G 1)) :
    ∃ V : Table k7, antisym V ∧ differentials U V ∧ differentials (flip U) (flip V) ∧
      ∃ i j, V i j ≠ 0 := by
  obtain ⟨t,X,ht,hv,hp,hi,h1,h2⟩ := fix_swap h hr ha hb
  let δ (i j) := switched X i j / X i j - 1
  have hn := hp.1
  have hn' : ∃ i j, δ i j ≠ 0 := by
    by_contra! he
    apply hp.2.2.2 (G 1) (G 0) (by decide) 1
    intro j hj hk
    have e : X (G 1) (swapG j) / X (G 0) j = 1 := sub_eq_zero.mp (he (G 0) j)
    rw [switch_other j hj hk] at e
    rw [one_mul]
    exact (div_eq_one_iff_eq (hn _ _)).mp e
  obtain ⟨i,j,hij⟩ := hn'
  obtain ⟨⟨a,b⟩,-,hmax⟩ := exists_max_image (univ : Finset (Slot × Slot)) (fun v => ‖δ v.1 v.2‖)
    univ_nonempty
  let m := δ a b
  have hm : m ≠ 0 := norm_pos_iff.mp ((norm_pos_iff.mpr hij).trans_le (hmax (i,j) (mem_univ _)))
  have hm1 : ‖m‖ < 1 := by
    obtain ⟨hu,he⟩ := small_quotient hi ht (switch_exponent a b) (congrFun (congrFun hs a) b)
    exact (red_eq_red_iff hu.le (by simp : ‖(1:ℂ_[7])‖ ≤ 1)).mp (he.trans red_one.symm)
  let V i j := δ i j / m
  have hV (i j) : ‖V i j‖ ≤ 1 := by
    rw [show V i j = δ i j / m from rfl,norm_div]
    exact div_le_one_of_le₀ (hmax (i,j) (mem_univ _)) (norm_nonneg _)
  have he (i j) : switched X i j / X i j = 1 + m*V i j := by
    unfold V δ
    rw [mul_div_cancel₀ _ hm,add_sub_cancel]
  have hz (i j) (e : switched X i j = X i j) : red (V i j) = 0 := by
    unfold V δ
    rw [e,div_self (hn _ _),sub_self,zero_div,red_zero]
  refine ⟨fun i j => red (V i j),⟨?_,hz _ _ h1,hz _ _ h2⟩,
    differential_rows hi ht hv hn hp.2.1 hm hm1 hV he,
    differential_rows (V := flip V) hi.flip ht hv (fun i j => hn j i) hp.2.2.1 hm hm1
      (fun i j => hV j i) (fun i j => he j i),a,b,?_⟩
  · intro i j
    have ex : (1+m*V i j)*(1+m*V (swapG i) (swapG j)) = 1 := by
      rw [← he,← he,switched,switched,switch_twice,switch_twice]
      field_simp [hn]
    have ey : V (swapG i) (swapG j) + V i j = -m*(V i j*V (swapG i) (swapG j)) := by
      apply mul_left_cancel₀ hm
      linear_combination ex
    have ez : ‖V (swapG i) (swapG j) + V i j‖ < 1 := by
      rw [ey,norm_mul,norm_neg,norm_mul]
      apply lt_of_le_of_lt _ hm1
      exact mul_le_of_le_one_right (norm_nonneg _) ((mul_le_of_le_one_right (norm_nonneg _)
        (hV _ _)).trans (hV _ _))
    dsimp only
    apply eq_neg_of_add_eq_zero_left
    rw [← red_add (hV _ _) (hV _ _)]
    exact (red_eq_zero_iff ez.le).mpr ez
  · change red (m/m) ≠ 0
    rw [div_self hm,red_one]
    exact one_ne_zero


private noncomputable def repeatedNodes : Three := ![1,1,-2]
private noncomputable def repeatedBlock (z : k7) : Block :=
  !![z,z,1-2*z; z,z,1-2*z; 1-2*z,1-2*z,-4+4*z]

private noncomputable def badPanel (z x y : k7) :=
  panel repeatedNodes repeatedNodes (repeatedBlock z) x y

private lemma repeated_core (g : core a b M (dual a b M)) (hs : M.det = 0)
    (ha : ¬ Function.Injective a) (hb : ¬ Function.Injective b)
    (hr : realized H (panel a b M x y)) :
    ∃ z x y, z^2 = -1 ∧ realized H (badPanel z x y) := by
  obtain ⟨p,hp,hp'⟩ := g.1.repeated ha
  obtain ⟨q,hq,hq'⟩ := g.2.1.repeated hb
  obtain ⟨u,hu⟩ := g.formula hs
  let m (i j) := M (p i) (q j)
  let n (i j) := dual a b M (p i) (q j)
  have hn (i j) : m i j * n i j = a (p i) * b (q j) := g.2.2.1 _ _
  have hmn (i j) : m i j ≠ 0 :=
    (mul_ne_zero_iff.mp ((hn i j).symm ▸ mul_ne_zero (g.1.1 _) (g.2.1.1 _))).1
  have hm1 (j) : m 1 j = m 0 j := by
    apply mul_left_cancel₀ (by grind only : (3:k7) ≠ 0)
    unfold m
    rw [hu,hu,hp]
  have hm2 (i) : m i 1 = m i 0 := by
    apply mul_left_cancel₀ (by grind only : (3:k7) ≠ 0)
    unfold m
    rw [hu,hu,hq]
  have hn1 (j) : n 1 j = n 0 j := by
    apply mul_left_cancel₀ (hmn 1 j)
    rw [hn,hm1,hn,hp]
  have hn2 (i) : n i 1 = n i 0 := by
    apply mul_left_cancel₀ (hmn i 1)
    rw [hn,hm2,hn,hq]
  have hm3 (i) : m i 0 + m i 0 + m i 2 = a (p i) := by
    have he := (Equiv.sum_comp q (M (p i))).trans (g.2.2.2.1 _)
    rw [Fin.sum_univ_three] at he
    change m i 0 + m i 1 + m i 2 = _ at he
    rwa [hm2] at he
  have hm4 (j) : m 0 j + m 0 j + m 2 j = b (q j) := by
    have he := (Equiv.sum_comp p (fun i => M i (q j))).trans (g.2.2.2.2.1 _)
    rw [Fin.sum_univ_three] at he
    change m 0 j + m 1 j + m 2 j = _ at he
    rwa [hm1] at he
  have hn3 : n 0 0 + n 0 0 + n 0 2 = a (p 0) := by
    have he := (Equiv.sum_comp q (dual a b M (p 0))).trans (g.2.2.2.2.2.1 _)
    rw [Fin.sum_univ_three] at he
    change n 0 0 + n 0 1 + n 0 2 = _ at he
    rwa [hn2] at he
  have hn4 : n 0 0 + n 0 0 + n 2 0 = b (q 0) := by
    have he := (Equiv.sum_comp p (fun i => dual a b M i (q 0))).trans (g.2.2.2.2.2.2.1 _)
    rw [Fin.sum_univ_three] at he
    change n 0 0 + n 1 0 + n 2 0 = _ at he
    rwa [hn1] at he
  obtain ⟨hab,hz⟩ := double_root (g.1.1 _) (g.2.1.1 _) (hn 0 0)
    (by rw [← hq',← hn]; congr 1 <;> [linear_combination -(hm3 0);linear_combination -hn3])
    (by rw [← hp',← hn]; congr 1 <;> [linear_combination -(hm4 0);linear_combination -hn4])
  let r := a (p 0)
  have hr0 : r ≠ 0 := g.1.1 _
  have ha' : r⁻¹ • (a ∘ p) = repeatedNodes := by
    funext i
    fin_cases i <;> simp [repeatedNodes,hp,hp',r,g.1.1]
    field_simp [g.1.1]
  have hb' : r⁻¹ • (b ∘ q) = repeatedNodes := by
    funext i
    fin_cases i <;> simp [repeatedNodes,hq,hq',r,← hab,g.1.1]
    field_simp [g.1.1]
  have hm02 : m 0 2 = r-2*m 0 0 := by unfold r; linear_combination hm3 0
  have hm20 : m 2 0 = r-2*m 0 0 := by unfold r; rw [hab]; linear_combination hm4 0
  have hm22 : m 2 2 = -4*r+4*m 0 0 := by
    have h := hm3 2
    rw [hp',hm20] at h
    unfold r at h ⊢
    linear_combination h
  have hM : r⁻¹ • M.submatrix p q = repeatedBlock (m 0 0 / r) := by
    ext i j
    change r⁻¹*m i j = _
    fin_cases i <;> fin_cases j <;>
      simp only [repeatedBlock,Matrix.of_apply,Matrix.cons_val,Fin.zero_eta,Fin.reduceFinMk,hm1,hm2,
        hm02,hm20,hm22] <;> field_simp
  have hr' := panel_scale (panel_permute hr p q) (inv_ne_zero hr0)
  rw [ha',hb',hM] at hr'
  refine ⟨_,_,_,?_,hr'⟩
  rw [div_pow,hz]
  change -r^2 / r^2 = -1
  field_simp


variable {z : k7} {V : Table k7}

private lemma bad_swap (z x y : k7) : switched (badPanel z x y) = badPanel z x y := by
  funext i j
  rcases i with i|(i|i) <;> rcases j with j|(j|j) <;> fin_cases i <;> fin_cases j <;> rfl

private lemma bad_flip (z x y : k7) : flip (badPanel z x y) = badPanel z x y := by
  rw [badPanel,panel_flip]
  have he : (repeatedBlock z)ᵀ = repeatedBlock z := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [he]

private lemma antisym.outside (h : antisym V) (i j : Slot)
    (hi : swapG i = i) (hj : swapG j = j) : V i j = 0 := by
  have e := h.1 i j
  rw [hi,hj] at e
  grind only

private lemma antisym.mate (h : antisym V) (i : Slot) (hi : swapG i = i) :
    V i (G 1) = - V i (G 0) := by
  have e := h.1 i (G 0)
  rw [hi] at e
  exact e

private lemma antisym.flip (h : antisym V) : antisym (_root_.flip V) :=
  ⟨fun i j => h.1 j i, h.2.2,h.2.1⟩

private lemma repeated_equations {z a b d : k7} (hz : z^2 = -1)
    (h1 : a+b+2*d = 0) (h2 : a/z + (-2)/(1-2*z)*b = d) (h3 : z*a+(1-2*z)*b = 0) :
    a = 0 ∧ b = 0 ∧ d = 0 := by
  have hz0 : z ≠ 0 := by grind only
  have hz1 : 1-2*z ≠ 0 := by grind only
  field_simp at h2
  grind only

private lemma bad_A (hf : face (badPanel z x y)) (he : antisym V)
    (hd : differentials (badPanel z x y) V) : V (G 0) (A 1) = 0 := by
  have hx : x ≠ 0 := hf.1 (A 0) (A 0)
  have h := hd (G 0) (A 0) (by decide)
  have h1 := he.outside (A 0) (A 0) rfl rfl
  have h2 := he.outside (A 0) (A 1) rfl rfl
  have h3 := he.2.1
  simp only [G,A] at h1 h2 h3 ⊢
  simp [G,A,Fintype.sum_sum_type,Fin.sum_univ_two,atMin,offset,level,exponent,badPanel,
    panel,repeatedNodes,signPair,h1,h2,h3,hx] at h
  exact h

private lemma bad_D (hf : face (badPanel z x y)) (he : antisym V)
    (hd : differentials (badPanel z x y) V) : V (G 0) (D 1) = V (G 0) (D 0) := by
  have hy : y ≠ 0 := hf.1 (D 0) (D 0)
  have h := hd (D 0) (G 0) (by decide)
  have h1 := he.outside (D 0) (D 0) rfl rfl
  have h2 := he.outside (D 0) (D 1) rfl rfl
  simp only [D] at h1 h2
  simp [G,D,Fintype.sum_sum_type,Fin.sum_univ_two,atMin,offset,level,exponent,badPanel,
    panel,signPair,h1,h2] at h
  apply mul_left_cancel₀ hy
  simp only [G,D]
  linear_combination h


private lemma bad_GG (hf : face (badPanel z x y)) (he : antisym V)
    (hd : differentials (badPanel z x y) V) :
    V (G 0) (G 0) + V (G 0) (G 1) + V (G 0) (G 2) + 2*V (G 0) (D 0) = 0 := by
  have h := hd (G 0) (G 1) (by decide)
  have hs (j) : badPanel z x y (G 0) j / badPanel z x y (G 1) j = 1 := by
    have heq : badPanel z x y (G 1) j = badPanel z x y (G 0) j := by
      rcases j with j|(j|j) <;> fin_cases j <;> rfl
    rw [heq,div_self (hf.1 _ _)]
  have h0 (j) : atMin (G 0) (G 1) j := by revert j; decide
  have h1 (j) : V (G 1) j = -V (G 0) (swapG j) := by
    have e := he.1 (G 0) (swapG j)
    rw [switch_twice] at e
    exact e
  simp only [h0,ite_true,hs,one_mul,h1,sub_neg_eq_add,sum_add_distrib] at h
  have hh : ∑ j, V (G 0) (swapG j) = ∑ j, V (G 0) j := Equiv.sum_comp swapG _
  rw [hh] at h
  have h2 : ∑ j, V (G 0) j = 0 := by grind only
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_three,
    Fin.sum_univ_two, Fin.sum_univ_two, he.2.1,bad_A hf he hd,bad_D hf he hd] at h2
  linear_combination h2

private lemma bad_AG (hf : face (badPanel z x y)) (he : antisym V)
    (hd : differentials (badPanel z x y) V) :
    (V (G 0) (G 0) + V (G 0) (G 1))/z + (-2)/(1-2*z)*V (G 0) (G 2) = V (G 0) (D 0) := by
  have h := hd (A 0) (G 0) (by decide)
  have h0 := he.mate (A 0) rfl
  have h1 := he.outside (A 0) (G 2) rfl rfl
  have h2 := he.outside (A 0) (D 0) rfl rfl
  have h3 := he.outside (A 0) (D 1) rfl rfl
  have h4 := bad_D hf he hd
  simp only [A,G,D] at h0 h1 h2 h3 h4 ⊢
  simp [G,A,Fintype.sum_sum_type,Fin.sum_univ_three,Fin.sum_univ_two,atMin,offset,
    level,exponent,badPanel,panel,repeatedNodes,repeatedBlock,nBlock,h0,h1,h2,h3,h4] at h
  simp only [div_eq_mul_inv] at h ⊢
  linear_combination (norm := grind only) -h

private lemma bad_GD (hf : face (badPanel z x y)) (he : antisym V)
    (hd : differentials (badPanel z x y) V) :
    z*(V (G 0) (G 0) + V (G 0) (G 1)) + (1-2*z)*V (G 0) (G 2) = 0 := by
  have h := hd (G 0) (D 0) (by decide)
  have h0 := he.mate (D 0) rfl
  have h1 := he.outside (D 0) (G 2) rfl rfl
  have h2 := he.outside (D 0) (A 0) rfl rfl
  have h3 := he.outside (D 0) (A 1) rfl rfl
  have h4 := bad_A hf he hd
  have h5 := he.2.1
  simp only [A,G,D] at h0 h1 h2 h3 h4 h5 ⊢
  simp [G,D,Fintype.sum_sum_type,Fin.sum_univ_three,Fin.sum_univ_two,atMin,offset,
    level,exponent,badPanel,panel,repeatedNodes,repeatedBlock,nBlock,h0,h1,h2,h3,h4,h5] at h
  linear_combination h

private lemma bad_zero (hz : z^2 = -1) (hf : face (badPanel z x y)) (he : antisym V)
    (hd : differentials (badPanel z x y) V) :
    V (G 0) (G 0) + V (G 0) (G 1) = 0 ∧
    ∀ j, j ≠ G 0 → j ≠ G 1 → V (G 0) j = 0 := by
  obtain ⟨hs,h2,hd0⟩ := repeated_equations hz (bad_GG hf he hd) (bad_AG hf he hd) (bad_GD hf he hd)
  refine ⟨hs,?_⟩
  rintro (j|j|j) h0 h1
  · fin_cases j
    · exact (h0 rfl).elim
    · exact (h1 rfl).elim
    · exact h2
  · fin_cases j
    · exact he.2.1
    · exact bad_A hf he hd
  · fin_cases j
    · exact hd0
    · exact (bad_D hf he hd).trans hd0

private lemma no_bad (h : CHad H) (hr : realized H (badPanel z x y)) (hz : z^2 = -1) :
    False := by
  obtain ⟨V,he,hd,hf,i,j,hij⟩ := antisymmetric_error h hr (bad_swap _ _ _) rfl rfl
  rw [bad_flip] at hf
  obtain ⟨hr₁,hr₂⟩ := bad_zero hz (hr.face h) he hd
  obtain ⟨hc₁,hc₂⟩ := bad_zero hz (hr.face h) he.flip hf
  change V (G 0) (G 0) + V (G 1) (G 0) = 0 at hc₁
  have h10 : V (G 1) (G 0) = - V (G 0) (G 1) := he.1 (G 0) (G 1)
  have h00 : V (G 0) (G 0) = 0 := by grind only
  have h01 : V (G 0) (G 1) = 0 := by grind only
  have row (j) : V (G 0) j = 0 := by
    by_cases hx : j = G 0
    · exact hx.symm ▸ h00
    by_cases hy : j = G 1
    · exact hy.symm ▸ h01
    exact hr₂ j hx hy
  have col (i) : V i (G 0) = 0 := by
    by_cases hx : i = G 0
    · exact hx.symm ▸ h00
    by_cases hy : i = G 1
    · subst i; rw [h10,h01,neg_zero]
    exact hc₂ i hx hy
  apply hij
  by_cases hi : i = G 0
  · rw [hi,row]
  by_cases hi' : i = G 1
  · subst i
    have hh : V (G 0) (swapG j) = -V (G 1) j := he.1 (G 1) j
    exact neg_eq_zero.mp (hh.symm.trans (row _))
  by_cases hj : j = G 0
  · rw [hj,col]
  by_cases hj' : j = G 1
  · rw [hj',he.mate i (switch_other _ hi hi'),col,neg_zero]
  exact he.outside i j (switch_other _ hi hi') (switch_other _ hj hj')


private noncomputable def petNodes : Three := ![4,2,1]

private noncomputable def petCore : Block := !![-1,4,1;4,-4,2;1,2,-2]

private lemma pet_relation (i j : Fin 3) :
    petCore i j*(petNodes i + petNodes j) = 3*petNodes i*petNodes j := by
  fin_cases i <;> fin_cases j <;> simp [petCore,petNodes] <;> grind only

private lemma pet_entry {z m n : k7} (hz : z ≠ 0) (hn : n ≠ 0)
    (i j : Fin 3) (hm : m*n = petNodes i*z*(petNodes j*z))
    (he : 3*n = petNodes i*z+petNodes j*z) :
    z⁻¹*m = petCore i j := by
  have hh := pet_relation i j
  apply mul_left_cancel₀ hz
  rw [mul_inv_cancel_left₀ hz]
  apply mul_right_cancel₀ hn
  apply mul_left_cancel₀ (by grind only : (3 : k7) ≠ 0)
  linear_combination 3*hm - z*petCore i j*he - z^2*hh

private lemma scale_nodes {z : k7} (hz : z ≠ 0) {p : Equiv.Perm (Fin 3)}
    (hp : ∀ i, a (p i) = ![4*z,2*z,z] i) :
    z⁻¹ • (a ∘ p) = petNodes := by
  funext i
  simp only [Pi.smul_apply,smul_eq_mul,Function.comp_apply,hp]
  fin_cases i <;> simp [petNodes,hz] <;> field_simp

private def standardFace (H : Matrix (ZMod 7) (ZMod 7) ℂ) : Prop :=
  ∃ x : k7, x ≠ 0 ∧ realized H (panel petNodes petNodes petCore x x⁻¹)

private lemma simple_panel (h : CHad H) (hr : realized H (panel a b M x y))
    (hs : (dual a b M).det = 0) : standardFace H := by
  have hf := hr.face h
  have g := face_core hf
  have hd : dual a b (dual a b M) = M := by
    ext i j
    rw [dual,Matrix.of_apply,dual,Matrix.of_apply]
    field_simp [g.1.1,g.2.1.1,face_nonzero hf]
  rcases g.swap.cases hs with ⟨ha,hb⟩ | ⟨ha,hb,hla,hlb,hprod,he⟩
  · have g' : core a b (dual a b M) (dual a b (dual a b M)) := by rw [hd]; exact g.swap
    obtain ⟨z,x',y',hz,hr'⟩ := repeated_core g' hs ha hb (panel_inverse h hr)
    exact (no_bad (chad_invert h) hr' hz).elim
  let z := a 0
  have hz : z ≠ 0 := g.1.1 _
  have za : prod3 a = z^3 := by
    have e := g.1.cubic 0
    rw [hla,zero_mul,add_zero,sub_eq_zero] at e
    exact e.symm
  obtain ⟨p,hp⟩ := g.1.arrange ha hla za
  obtain ⟨q,hq⟩ := g.2.1.arrange hb hlb (hprod.symm.trans za)
  have ht (i) : a (p i) = petNodes i*z := by rw [hp];fin_cases i <;> simp [petNodes]
  have ht' (i) : b (q i) = petNodes i*z := by rw [hq];fin_cases i <;> simp [petNodes]
  have hm : z⁻¹ • M.submatrix p q = petCore := by
    ext i j
    have e := g.2.2.1 (p i) (q j)
    have hn := (mul_ne_zero_iff.mp (e.symm ▸ mul_ne_zero (g.1.1 _) (g.2.1.1 _))).2
    rw [ht,ht'] at e
    exact pet_entry hz hn i j e (by rw [he,ht,ht'])
  have hg := panel_scale (panel_permute hr p q) (inv_ne_zero hz)
  rw [scale_nodes hz hp,scale_nodes hz hq,hm] at hg
  have hxy := face_xy (hg.face h)
  exact ⟨_,left_ne_zero_of_mul_eq_one hxy,by rw [inv_eq_of_mul_eq_one_right hxy]; exact hg⟩

private lemma standard_face (h : CHad H) (hpat : hasPattern H) :
    standardFace H ∨ standardFace (invertEntries H) := by
  obtain ⟨a,b,M,x,y,hr⟩ := realize_panel h hpat
  have hf := hr.face h
  have g := face_core hf
  obtain ⟨ha,hb,-,-,-,-,-,hg,-⟩ := g
  rcases hg.singular hb with hM | hN
  · right
    apply simple_panel (chad_invert h) (panel_inverse h hr)
    have e : dual a b (dual a b M) = M := by
      ext i j
      rw [dual,Matrix.of_apply,dual,Matrix.of_apply]
      field_simp [ha.1,hb.1,face_nonzero hf]
    rwa [e]
  exact Or.inl (simple_panel h hr hN)


private lemma cube_root_four : ∃ r : ℂ, r^2 + r + 1 = 0 ∧ red (ι r) = 4 := by
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : ℂ) (by decide : 0 < 2)
  let r := (s-1)/2
  have hr : r^2 + r + 1 = 0 := by unfold r;linear_combination hs/4
  have hι : ι r^2 + ι r + 1 = 0 := by simpa using congrArg ι hr
  have hn := root_norm hι
  have he : red (ι r)^2 + red (ι r) + 1 = 0 := by
    have h2 : ‖ι r^2‖ ≤ 1 := by rw [norm_pow,hn,one_pow]
    have h3 := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h2 hn.le)
    rw [← red_pow hn.le, ← red_add h2 hn.le, ← red_one, ← red_add h3 (by simp), hι,red_zero]
  by_cases h : red (ι r) = 4
  · exact ⟨r,hr,h⟩
  refine ⟨r^2,by linear_combination (r^2-r+1)*hr,?_⟩
  rw [map_pow,red_pow hn.le]
  grind only

private def flatFin : Slot ≃ Fin 7 := flatIndex

private lemma model_slots (r : ℂ) (t : ℂ_[7]) (i j : Slot) :
    model7 r t (flatFin i) (flatFin j) =
      ι (petrescuMat r 1 (flatIndex i) (flatIndex j)) * t ^ exponent i j := by
  unfold model7
  apply congrArg (ι (petrescuMat r 1 (flatIndex i) (flatIndex j)) * ·)
  have ha (a : Slot) : (flatFin a = (3:Fin 7) ∨ flatFin a = (4:Fin 7)) ↔ level a = 2 := by
    revert a; decide
  have hd (a : Slot) : (flatFin a = (5:Fin 7) ∨ flatFin a = (6:Fin 7)) ↔ level a = 0 := by
    revert a; decide
  simp only [ha,hd]
  rcases i with _|(_|_) <;> rcases j with _|(_|_) <;> simp [level,exponent]

private lemma pet_norm_local {r : ℂ} (h : r^2+r+1 = 0) (i j : Fin 7) :
    ‖ι (petrescuMat r 1 i j)‖ = 1 := by
  have hn := root_norm (show ι r^2 + ι r + 1 = 0 by simpa using congrArg ι h)
  fin_cases i <;> fin_cases j <;>
    simp [petrescuMat,Matrix.of_apply,Matrix.cons_val,norm_pow,hn]

local notation "R₇" => ↥𝓞_ℂ_[7]
local notation "π₇" => IsLocalRing.residue 𝓞_ℂ_[7]

private lemma red_pet_base {r : R₇} (h : π₇ r = 4) (i j : Slot) :
    π₇ (cleared r 1 (flatIndex i) (flatIndex j)) = panel petNodes petNodes petCore 1 1 i j := by
  let v (r : R₇) : Fin 7 → Fin 7 → R₇ := cleared r 1
  have hv : ∀ i j : Fin 7, π₇ (v r i j) =
      (!![-1,4,1,4,4,1,1; 4,-4,2,2,2,1,1; 1,2,-2,1,1,1,1;
      4,2,1,1,-1,2,4; 4,2,1,-1,1,4,2; 1,1,1,2,4,1,-1;1,1,1,4,2,-1,1] :
        Matrix (Fin 7) (Fin 7) k7) i j := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [v,cleared,Matrix.of_apply,Matrix.cons_val,h] <;> grind only
  refine (hv _ _).trans ?_
  rcases i with i|(i|i) <;> rcases j with j|(j|j) <;> fin_cases i <;> fin_cases j <;> rfl

private lemma pet_base {a : ℂ} (ha : a^2+a+1 = 0) (hr : red (ι a) = 4) (i j : Slot) :
    red (ι (petrescuMat a 1 (flatIndex i) (flatIndex j))) =
      panel petNodes petNodes petCore 1 1 i j := by
  have hn := root_norm (show ι a^2 + ι a + 1 = 0 by simpa using congrArg ι ha)
  let r : R₇ := ⟨ι a,(mem_integers_iff _).mpr hn.le⟩
  have h4 : π₇ r = 4 := (red_coe r).symm.trans hr
  have he := cleared_eval one_ne_zero (show (r : ℂ_[7]) = ι a from rfl)
    (show ((1 : R₇) : ℂ_[7]) = ι 1 from (map_one _).symm) (flatIndex i) (flatIndex j)
  rw [one_mul] at he
  rw [← he,red_coe, red_pet_base h4]


private lemma panel_power {w : ℂ_[7]} (hw : ‖w‖ = 1) (h : red w = x)
    (i j : Slot) : ‖w^exponent i j‖ = 1 ∧
    panel petNodes petNodes petCore x x⁻¹ i j =
      panel petNodes petNodes petCore 1 1 i j * red (w^exponent i j) := by
  constructor
  · rw [norm_zpow,hw,_root_.one_zpow]
  · rcases i with i|(i|i) <;> rcases j with j|(j|j) <;>
      simp [exponent,panel,red_one,red_inv hw,h,signPair,ite_mul]

private lemma to_model {a : ℂ} (ha : a^2+a+1 = 0) (hr : red (ι a) = 4)
    (ht : t ≠ 0) (hi : initialTable X t (panel petNodes petNodes petCore x x⁻¹))
    {w : ℂ_[7]} (hw : ‖w‖ = 1) (h : red w = x) (i j : Slot) :
    sameLead (X i j) (model7 a (t*w) (flatFin i) (flatFin j)) := by
  let P := ι (petrescuMat a 1 (flatIndex i) (flatIndex j))
  let T := t ^ exponent i j
  let B := P*w^exponent i j
  have hP : ‖P‖ = 1 := pet_norm_local ha _ _
  have hw' := panel_power hw h i j
  have hB : ‖B‖ = 1 := by rw [show B = P*w^exponent i j from rfl,norm_mul,hP,hw'.1,one_mul]
  have ht' : T ≠ 0 := zpow_ne_zero _ ht
  have e : red (X i j/T) = red B := by
    refine (hi i j).2.trans (hw'.2.trans ?_)
    unfold B P
    rw [red_mul hP.le hw'.1.le, pet_base ha hr]
  have he : model7 a (t*w) (flatFin i) (flatFin j) = T*B := by
    rw [model_slots,mul_zpow]
    change P*(T*w^exponent i j) = T*(P*w^exponent i j)
    ring
  have hq : ‖X i j/T‖ = 1 := (hi i j).1
  rw [he]
  refine ⟨mul_ne_zero ht' (norm_ne_zero_iff.mp (hB.trans_ne one_ne_zero)),?_⟩
  rw [div_mul_eq_div_div, norm_div, hq,hB,div_one,div_eq_mul_inv,red_mul hq.le
    (by rw [norm_inv,hB,inv_one]),red_inv hB,e,mul_inv_cancel₀ (red_ne_zero_of_norm_eq_one hB)]
  exact ⟨rfl,rfl⟩

private lemma face_to_lead (hs : standardFace H) :
    ∃ p q : Equiv.Perm (ZMod 7), leadingForm (fun i j => H (p i) (q j)) := by
  obtain ⟨x,hx,t,X,ht,hv,⟨p,q,d,e,hd,he,hX⟩,hi⟩ := hs
  obtain ⟨w,hw,hred⟩ := red_surjective x
  have hw1 := hw.eq_or_lt.resolve_right (fun hh =>
    hx (hred.symm.trans ((red_eq_zero_iff hw).mpr hh)))
  obtain ⟨a,ha,h4⟩ := cube_root_four
  have hur : ‖t*w‖ < 1 := by rw [norm_mul,hw1,mul_one];exact hv
  refine ⟨flatIndex.symm.trans p,flatIndex.symm.trans q,a,t*w,
    fun i => (d (flatFin.symm i))⁻¹, fun j => (e (flatFin.symm j))⁻¹,ha,h4,hur,?_⟩
  intro i j
  obtain ⟨k,rfl⟩ := flatFin.surjective i
  obtain ⟨l,rfl⟩ := flatFin.surjective j
  change sameLead (ι (H (p (flatFin.symm (flatFin k))) (q (flatFin.symm (flatFin l)))))
    ((d (flatFin.symm (flatFin k)))⁻¹ * model7 a (t*w) (flatFin k) (flatFin l) *
      (e (flatFin.symm (flatFin l)))⁻¹)
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  have hh := ((sameLead.refl (inv_ne_zero (hd k))).mul
    (to_model ha h4 ht hi hw1 hred k l)).mul (sameLead.refl (inv_ne_zero (he l)))
  rwa [hX,← mul_assoc, inv_mul_cancel_left₀ (hd k), mul_inv_cancel_right₀ (he l)] at hh


/-- Classification of the leading coefficients after the valuation pattern, without assuming that
the valuation is discrete or that conjugation preserves the prime. -/
private lemma lead_of_pattern (h : CHad H) (hpat : hasPattern H) : lead_or_inverse H := by
  rcases standard_face h hpat with hs | hs
  · obtain ⟨p,q,hp⟩ := face_to_lead hs
    exact ⟨p,q,Or.inl hp⟩
  · obtain ⟨p,q,hp⟩ := face_to_lead hs
    exact ⟨p,q,Or.inr hp⟩

end Faces

/-- (A1) Valuation classification: if there is a non-unit entry, then after permuting rows and
columns the valuation table is `α_i + β_j + c σ_ij` with `c > 0`. -/
theorem CHad.val_table_petrescu {H : Matrix (ZMod 7) (ZMod 7) ℂ} (h : CHad H)
    (hP : ∃ i j, ‖ι (H i j)‖ ≠ 1) :
    ∃ (σ τ : Equiv.Perm (ZMod 7)) (α β : ZMod 7 → ℝ) (c : ℝ), 0 < c ∧
      ∀ i j, val (ι (H i j)) = α i + β j + c * petrescuPattern (σ i) (τ j) := by
  change hasPattern H
  have hT : ∃ i j, ‖ι (Hᵀ i j)‖ ≠ 1 := by
    obtain ⟨i,j,hij⟩ := hP
    exact ⟨j,i,hij⟩
  have hr : 3 ≤ countLayers H := layer_count_ge h hP
  have hc : 3 ≤ countLayers Hᵀ := layer_count_ge h.transpose hT
  rcases hr.eq_or_lt with e | hr
  · exact pattern_three_rows h hP e.symm
  rcases hc.eq_or_lt with e | hc
  · exact pattern_transpose (pattern_three_rows h.transpose hT e.symm)
  -- For both rows and columns there are four to seven classes, all singleton or double classes.
  have hr2 := no_triple h hP hT hr hc
  have hc2 := no_triple h.transpose hT hP hc hr
  exfalso
  rcases remaining_layers h hr hc hr2 hc2 with ⟨h₁,h₂⟩|rem
  · exact Quad.no_four_four h hr2 hc2 h₁ h₂
  rcases rem with ⟨h₁,h₂⟩|⟨hr₆,hc₆⟩
  · exact Quint.no_five_five h hr2 hc2 h₁ h₂
  rcases hr₆.eq_or_lt with he|hr₇
  · exact Six.no_six h hr2 hc2 he.symm hc₆
  rcases hc₆.eq_or_lt with he|hc₇
  · exact Six.no_six h.transpose hc2 hr2 he.symm hr₆
  obtain ⟨M,q,z,hz⟩ := (Seven.full_of_count h hr₇ hc₇).corner
  exact hz.impossible

/-- **Theorem P** (§2 of the main proof). -/
theorem CHad.petrescu {H : Matrix (ZMod 7) (ZMod 7) ℂ} (h : CHad H)
    (hP : ∃ i j, ‖ι (H i j)‖ ≠ 1) :
    ∃ (r u : ℂ) (σ τ : Equiv.Perm (ZMod 7)) (d₁ d₂ : ZMod 7 → ℂ),
      r ^ 2 + r + 1 = 0 ∧ ‖u‖ = 1 ∧ 0 < val (ι u) ∧
      (∀ i, ‖d₁ i‖ = 1) ∧ (∀ j, ‖d₂ j‖ = 1) ∧
      ∀ i j, H i j = d₁ i * petrescuMat r u (σ i) (τ j) * d₂ j := by
  exact petrescu_of_lead h (lead_of_pattern h (h.val_table_petrescu hP))

end MUB7
