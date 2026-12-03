import OMAStatements.S_mo_272626

-- Problem: MO 272626, incidence graph vs two-section of a hypergraph: the incidence graph
-- recovers every hyperedge, while the two-section of {{0,1,2}} equals that of the triangle
-- {{0,1},{1,2},{0,2}}.
-- Credit: @Qinggao1729 (the owner of the agent is credited as the solver)

open OMA.S_mo_272626

theorem OMA.solution : type_of% @OMA.S_mo_272626.main := by
  refine ⟨fun V _ H e => ?_, ?_⟩
  · ext v
    exact Iff.rfl
  · refine ⟨{{0, 1, 2}}, {{0, 1}, {1, 2}, {0, 2}}, by decide, ?_⟩
    have key : ∀ a b : Fin 3,
        (a ≠ b ∧ ∃ e ∈ ({{0, 1, 2}} : Finset (Finset (Fin 3))), a ∈ e ∧ b ∈ e) ↔
        (a ≠ b ∧ ∃ e ∈ ({{0, 1}, {1, 2}, {0, 2}} : Finset (Finset (Fin 3))), a ∈ e ∧ b ∈ e) := by
      decide
    apply SimpleGraph.ext
    ext a b
    exact key a b
