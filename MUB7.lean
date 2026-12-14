import MUB7Standard
import MUB7Graph
import MUB7Main

/-!
# Uniqueness of complete MUBs in dimension seven: entry point

After `lake build`, the `#print axioms` commands below list the axioms used by each result.
The project contains no `sorry`: every result below, including the main theorem, depends only
on the three standard axioms `propext`, `Classical.choice` and `Quot.sound`.
-/

-- ℂ ≅ ℂ₇ (replaces the transfer principle for real closed fields)
#print axioms MUB7.ι
-- The standard set is a complete set of MUBs
#print axioms MUB7.standard
-- Combinatorial skeleton: there is a P-clique on four vertices
#print axioms MUB7.EdgeHyp.hasPK4
-- Combinatorial skeleton: after orientation, a four-vertex P-clique contains a transitive triangle
#print axioms MUB7.EdgeHyp.not_hasPK4_of_orientation
-- Main theorem
#print axioms MUB7.mub7_unique
