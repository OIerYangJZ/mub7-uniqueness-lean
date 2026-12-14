import MUB7DeepLocal

/-!
# Conclusion of §3.3 of the main proof: deep edges form cliques of size at most three

From `deep_third` (the third edge is deep) and `deep_three_false` (no basis has three deep
edges) in `MUB7DeepLocal` we obtain the two forms needed in `MUB7Main`.
-/

namespace MUB7

/-- `notes/main-proof.md` §3.3: two deep edges with a common endpoint force the third edge to be
deep. -/
theorem deep_trans (S : CompleteMUB) {a b c : Fin 8} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (h1 : IsDeep S a b) (h2 : IsDeep S b c) : IsDeep S a c :=
  deep_third S (Ne.symm hab) hbc hac (IsDeep.symm S hab h1) h2

/-- `notes/main-proof.md` §3.3: no basis has three deep edges. -/
theorem deep_no_three (S : CompleteMUB) {a b c d : Fin 8} (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h1 : IsDeep S a b) (h2 : IsDeep S a c) (h3 : IsDeep S a d) : False :=
  deep_three_false S hab hac had hbc hbd hcd h1 h2 h3

end MUB7
