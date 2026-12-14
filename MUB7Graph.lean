import Mathlib

/-!
# The combinatorial skeleton of §§1 and 5 of the main proof

Following §1 of `notes/main-proof.md`, the 28 pairs among the eight bases fall into three classes:

* `P`: some cross-ratio is a non-unit;
* `U`: all cross-ratios are units and the reduction has rank greater than one;
* `D`: all cross-ratios are units and the reduction is the all-ones matrix.

The local properties established in the main proof (taken here as hypotheses):

* §4: there is no `U,U,U` triangle;
* §3: the connected components of `D` are cliques with at most three vertices (`D` is transitive
  and there is no four-vertex `D` clique);
* §5.1: there are no `P,P,U`, `D,P,U` or `P,P,D` triangles.

This file proves that, as soon as there are at least 7 vertices, these properties imply the
existence of a four-vertex `P` clique (the conclusion of §5.1). Moreover, for any orientation of
the `P` edges, a four-vertex `P` clique contains a transitive triangle (the combinatorial part of
§5.2).

Remark: instead of the count `28 - 16 - 7 = 5` of the main proof we use a direct degree
argument, so Mantel's theorem is not needed.
-/

set_option linter.unusedSectionVars false

namespace MUB7

inductive Label where
  | P | U | D
  deriving DecidableEq, Repr

open Label

section Graph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The edge-label properties provided by §§3, 4 and 5.1 of the main proof. -/
structure EdgeHyp (lab : V → V → Label) : Prop where
  symm : ∀ a b, lab a b = lab b a
  noUUU : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → lab a b = U → lab b c = U → lab a c ≠ U
  D_trans : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → lab a b = D → lab b c = D → lab a c = D
  D_noK4 : ∀ a b c d, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    lab a b = D → lab a c = D → lab a d = D → lab b c = D → lab b d = D → lab c d ≠ D
  noPPU : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → lab a b = P → lab b c = P → lab a c ≠ U
  noPPD : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → lab a b = P → lab b c = P → lab a c ≠ D
  noDPU : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → lab a b = D → lab b c = P → lab a c ≠ U

/-- There are four vertices pairwise joined by `P` edges. -/
def HasPK4 (lab : V → V → Label) : Prop :=
  ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    lab a b = P ∧ lab a c = P ∧ lab a d = P ∧ lab b c = P ∧ lab b d = P ∧ lab c d = P

/-- The set of neighbours of `x` along edges with label `l`. -/
def nbr (lab : V → V → Label) (x : V) (l : Label) : Finset V :=
  Finset.univ.filter (fun y => y ≠ x ∧ lab x y = l)

variable {lab : V → V → Label}

lemma mem_nbr {x y : V} {l : Label} : y ∈ nbr lab x l ↔ y ≠ x ∧ lab x y = l := by
  simp [nbr]

namespace EdgeHyp

variable (h : EdgeHyp lab)
include h

/-- `P` is transitive (since there are no `P,P,U` and `P,P,D` triangles). -/
lemma P_trans {a b c : V} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (h1 : lab a b = P) (h2 : lab b c = P) : lab a c = P := by
  have hU := h.noPPU a b c hab hbc hac h1 h2
  have hD := h.noPPD a b c hab hbc hac h1 h2
  cases hl : lab a c with
  | P => rfl
  | U => exact absurd hl hU
  | D => exact absurd hl hD

lemma symm_eq {a b : V} {l : Label} (hl : lab a b = l) : lab b a = l :=
  (h.symm b a).trans hl

/-- No vertex has both a `P` edge and a `D` edge. -/
lemma not_P_and_D {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z)
    (hP : lab x y = P) (hD : lab x z = D) : False := by
  have hyz : y ≠ z := by
    rintro rfl
    exact absurd (hP.symm.trans hD) (by decide)
  have hU := h.noDPU z x y (Ne.symm hxz) hxy (Ne.symm hyz) (h.symm_eq hD) hP
  cases hl : lab z y with
  | U => exact hU hl
  | D =>
    have := h.D_trans x z y hxz (Ne.symm hyz) hxy hD hl
    exact absurd (hP.symm.trans this) (by decide)
  | P =>
    have := h.P_trans hxy hyz hxz hP (h.symm_eq hl)
    exact absurd (hD.symm.trans this) (by decide)

/-- Every vertex has at most two `D` edges. -/
lemma card_nbr_D_le (x : V) : (nbr lab x D).card ≤ 2 := by
  by_contra hc
  replace hc := not_le.mp hc
  obtain ⟨a, b, c, ha, hb, hc', hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp hc
  rw [mem_nbr] at ha hb hc'
  have tr : ∀ {p q : V}, p ≠ x → lab x p = D → q ≠ x → lab x q = D → p ≠ q → lab p q = D :=
    fun hp hpD hq hqD hpq => h.D_trans _ x _ hp (Ne.symm hq) hpq (h.symm_eq hpD) hqD
  exact h.D_noK4 x a b c (Ne.symm ha.1) (Ne.symm hb.1) (Ne.symm hc'.1) hab hac hbc
    ha.2 hb.2 hc'.2 (tr ha.1 ha.2 hb.1 hb.2 hab) (tr ha.1 ha.2 hc'.1 hc'.2 hac)
    (tr hb.1 hb.2 hc'.1 hc'.2 hbc)

/-- If there is no four-vertex `P` clique, every vertex has at most two `P` edges. -/
lemma card_nbr_P_le (hno : ¬ HasPK4 lab) (x : V) : (nbr lab x P).card ≤ 2 := by
  by_contra hc
  replace hc := not_le.mp hc
  obtain ⟨a, b, c, ha, hb, hc', hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp hc
  rw [mem_nbr] at ha hb hc'
  have tr : ∀ {p q : V}, p ≠ x → lab x p = P → q ≠ x → lab x q = P → p ≠ q → lab p q = P :=
    fun hp hpP hq hqP hpq => h.P_trans hp (Ne.symm hq) hpq (h.symm_eq hpP) hqP
  exact hno ⟨x, a, b, c, Ne.symm ha.1, Ne.symm hb.1, Ne.symm hc'.1, hab, hac, hbc,
    ha.2, hb.2, hc'.2, tr ha.1 ha.2 hb.1 hb.2 hab, tr ha.1 ha.2 hc'.1 hc'.2 hac,
    tr hb.1 hb.2 hc'.1 hc'.2 hbc⟩

/-- If there is no four-vertex `P` clique, every vertex has at most two `P` and `D` edges in
total. -/
lemma card_PD_le (hno : ¬ HasPK4 lab) (x : V) :
    (nbr lab x P).card + (nbr lab x D).card ≤ 2 := by
  rcases Nat.eq_zero_or_pos (nbr lab x D).card with h0 | hpos
  · have := h.card_nbr_P_le hno x
    omega
  · rcases Nat.eq_zero_or_pos (nbr lab x P).card with h0' | hpos'
    · have := h.card_nbr_D_le x
      omega
    · exfalso
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
      obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos'
      rw [mem_nbr] at hy hz
      exact h.not_P_and_D (Ne.symm hy.1) (Ne.symm hz.1) hy.2 hz.2

/-- If `x` is a `U` neighbour of `v`, then every other `U` neighbour of `v` is joined to `x` by
a `P` or `D` edge. -/
lemma U_sub {v x : V} (hx : x ∈ nbr lab v U) :
    (nbr lab v U).erase x ⊆ nbr lab x P ∪ nbr lab x D := by
  intro y hy
  rw [Finset.mem_erase] at hy
  obtain ⟨hyx, hyv⟩ := hy
  rw [mem_nbr] at hyv hx
  rw [Finset.mem_union, mem_nbr, mem_nbr]
  have hU := h.noUUU x v y hx.1 (Ne.symm hyv.1) (Ne.symm hyx) (h.symm_eq hx.2) hyv.2
  cases hl : lab x y with
  | P => exact Or.inl ⟨hyx, rfl⟩
  | U => exact absurd hl hU
  | D => exact Or.inr ⟨hyx, rfl⟩

end EdgeHyp

lemma card_cover (x : V) :
    Fintype.card V - 1 ≤
      (nbr lab x P).card + (nbr lab x U).card + (nbr lab x D).card := by
  have hsub : Finset.univ.erase x ⊆ nbr lab x P ∪ nbr lab x U ∪ nbr lab x D := by
    intro y hy
    rw [Finset.mem_erase] at hy
    simp only [Finset.mem_union, mem_nbr]
    cases lab x y <;> simp [hy.1]
  calc Fintype.card V - 1 = (Finset.univ.erase x).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    _ ≤ (nbr lab x P ∪ nbr lab x U ∪ nbr lab x D).card := Finset.card_le_card hsub
    _ ≤ _ := (Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _)

/-- **Combinatorial conclusion of §5.1 of the main proof**: with at least seven vertices there
is a four-vertex `P` clique. -/
theorem EdgeHyp.hasPK4 (h : EdgeHyp lab) (hV : 7 ≤ Fintype.card V) : HasPK4 lab := by
  by_contra hno
  obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have h1 := card_cover (lab := lab) v
  have h2 := h.card_PD_le hno v
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (nbr lab v U).card)
  have h3 := Finset.card_le_card (h.U_sub hx)
  rw [Finset.card_erase_of_mem hx] at h3
  have h4 := Finset.card_union_le (nbr lab x P) (nbr lab x D)
  have h5 := h.card_PD_le hno x
  omega

/-- **Combinatorial part of §5.2 of the main proof**: orient every `P` edge (in at least one
direction). If there is no transitive triangle all of whose edges are `P`, then there is no
four-vertex `P` clique. -/
theorem EdgeHyp.not_hasPK4_of_orientation (h : EdgeHyp lab) (o : V → V → Prop)
    (htot : ∀ a b, a ≠ b → lab a b = P → o a b ∨ o b a)
    (hnt : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → lab a b = P → lab b c = P → lab a c = P →
      o a b → o b c → o a c → False) :
    ¬ HasPK4 lab := by
  rintro ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, pab, pac, pad, pbc, pbd, pcd⟩
  -- two outgoing edges
  have tout : ∀ y z, a ≠ y → a ≠ z → y ≠ z → lab a y = P → lab a z = P → lab y z = P →
      o a y → o a z → False := by
    intro y z hay haz hyz pay paz pyz oay oaz
    rcases htot y z hyz pyz with oyz | ozy
    · exact hnt a y z hay hyz haz pay pyz paz oay oyz oaz
    · exact hnt a z y haz (Ne.symm hyz) hay paz (h.symm_eq pyz) pay oaz ozy oay
  -- two incoming edges
  have tin : ∀ y z, a ≠ y → a ≠ z → y ≠ z → lab a y = P → lab a z = P → lab y z = P →
      o y a → o z a → False := by
    intro y z hay haz hyz pay paz pyz oya oza
    rcases htot y z hyz pyz with oyz | ozy
    · exact hnt y z a hyz (Ne.symm haz) (Ne.symm hay) pyz (h.symm_eq paz) (h.symm_eq pay)
        oyz oza oya
    · exact hnt z y a (Ne.symm hyz) (Ne.symm hay) (Ne.symm haz) (h.symm_eq pyz)
        (h.symm_eq pay) (h.symm_eq paz) ozy oya oza
  -- two of the three edges at vertex `a` have the same direction
  rcases htot a b hab pab with h1 | h1 <;> rcases htot a c hac pac with h2 | h2 <;>
    rcases htot a d had pad with h3 | h3 <;>
    first
    | exact tout b c hab hac hbc pab pac pbc h1 h2
    | exact tout b d hab had hbd pab pad pbd h1 h3
    | exact tout c d hac had hcd pac pad pcd h2 h3
    | exact tin b c hab hac hbc pab pac pbc h1 h2
    | exact tin b d hab had hbd pab pad pbd h1 h3
    | exact tin c d hac had hcd pac pad pcd h2 h3

end Graph

end MUB7
