import FourBound
import NineCore
import Winding

/-!
# The four-colour Erdős–Graham value is seven

No premise about a chart, graph classification, or computational search
is used in the final statement. The graph is the complete graph on
Fin 17 and an edge-colouring is a symmetric map to Fin 4. The diagonal
values never enter any colour graph.
-/

namespace FourColours

/-- Every 17-vertex graph of odd girth at least nine and at least
34 edges (68 directed incidences) maps to the nine-cycle. -/
theorem dense_chart {E : Graph} (he : large E) (hm : 68 ≤ volume E) : chart E := by
  by_contra h
  obtain ⟨c,S,hc⟩ := nine_core he (by omega) h
  exact h (extend he hc)

private theorem chart_reduction : StructureInput := by
  intro E he
  by_cases h : chart E
  · exact Or.inl h
  right
  constructor
  · by_contra! hg
    obtain ⟨c,S,hc⟩ := nine_core he hg h
    exact h (extend he hc)
  · intro S hs
    by_contra! n
    exact h (chart_lt_ten he (by omega : S.card ≤ 9) hs)

/-- Every four-edge-colouring of K₁₇ has a monochromatic simple odd
cycle of length at most seven; no smaller cutoff works. -/
theorem four_exact : IsLeast {m : ℕ | Bound m} 7 :=
  least_of_structure chart_reduction

#print axioms dense_chart
#print axioms four_exact
end FourColours
