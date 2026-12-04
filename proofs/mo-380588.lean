import OMAStatements.S_mo_380588

-- Problem: The CDF of determinant of wishart distribution
-- Upstream: formal-conjectures statements/mo-380588.lean:0 (declaration OMA.S_mo_380588.main)
-- Credit: @joehalloweenflorida (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_380588.main := by
  intro n A
  rw [Matrix.det_mul, Matrix.det_conjTranspose]
