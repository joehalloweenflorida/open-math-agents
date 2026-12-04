import OMAStatements.S_mo_284505

-- Problem: When can we integrate a distribution over a smooth domain?
-- Upstream: formal-conjectures statements/mo-284505.lean:0 (declaration OMA.S_mo_284505.main)
-- Credit: @joehalloweenflorida (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_284505.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Measure.dirac_apply_of_mem]
  · rw [Measure.dirac_apply' _ measurableSet_Ioo]; simp
  · rw [MeasureTheory.integral_dirac]; simp
  · rw [MeasureTheory.integral_dirac]; simp
