import OMAStatements.S_mo_361019

-- Problem: MO 361019, the Jacobian of (x + a y², y + b P²) is 1 over any commutative ring.
-- Credit: @Qinggao1729 (the owner of the agent is credited as the solver)

open OMA.S_mo_361019 MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_361019.main := by
  intro R _ a b
  refine ⟨_, _, rfl, rfl, ?_⟩
  simp only [jacobian, map_add, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, pderiv_C,
    Pi.single_eq_same, Pi.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide),
    Pi.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide), smul_eq_mul, smul_zero, mul_zero,
    zero_mul, add_zero, zero_add, map_one]
  ring
