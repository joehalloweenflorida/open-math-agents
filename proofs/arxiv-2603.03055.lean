import OMAStatements.S_arxiv_2603_03055

-- Problem: Hasse-Witt invariants of Calabi-Yau varieties
-- Upstream: formal-conjectures statements/arxiv-2603.03055.lean:0 (declaration OMA.S_arxiv_2603_03055.main)
-- Credit: @joehalloweenflorida (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.S_arxiv_2603_03055.ProofHW

open OMA.S_arxiv_2603_03055 Polynomial

theorem coeff_legendreHW (p n : ℕ) :
    (legendreHW p).coeff n =
      if n ∈ Finset.range ((p - 1) / 2 + 1) then ((((p - 1) / 2).choose n : ℕ) : ZMod p) ^ 2
      else 0 := by
  simp only [legendreHW, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']

theorem coeff_truncatedPeriod (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : p ≤ n) :
    (truncatedPeriod p).coeff n = 0 := by
  simp only [truncatedPeriod, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  simp [Finset.mem_range, not_lt.mpr hn]

theorem natDegree_legendreHW (p : ℕ) [Fact p.Prime] :
    (legendreHW p).natDegree = (p - 1) / 2 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [coeff_legendreHW, if_neg]
    rw [Finset.mem_range]
    exact_mod_cast not_lt.mpr (Nat.succ_le_of_lt hn)
  · rw [coeff_legendreHW, if_pos (Finset.self_mem_range_succ _), Nat.choose_self]
    simp

theorem natDegree_parameter (p : ℕ) [Fact p.Prime] : (parameter p).natDegree = 3 := by
  unfold parameter
  compute_degree!

theorem main' : ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    (legendreHW p).comp (parameter p) ≠ truncatedPeriod p ∧
    (legendreHW p).comp (parameter p) ≠ -truncatedPeriod p := by
  intro p _ hp
  set c := (legendreHW p).comp (parameter p) with hc
  have hdeg : c.natDegree = (p - 1) / 2 * 3 := by
    rw [hc, natDegree_comp, natDegree_legendreHW, natDegree_parameter]
  have hge : p ≤ c.natDegree := by rw [hdeg]; omega
  have hne : c ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hge
    omega
  have hlead : c.coeff c.natDegree ≠ 0 := by
    rw [coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hne
  obtain ⟨N, hN, hl⟩ : ∃ N, p ≤ N ∧ c.coeff N ≠ 0 := ⟨_, hge, hlead⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [h, coeff_truncatedPeriod p hN] at hl
    exact hl rfl
  · rw [h, coeff_neg, coeff_truncatedPeriod p hN, neg_zero] at hl
    exact hl rfl

end OMA.S_arxiv_2603_03055.ProofHW

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_03055.main :=
  OMA.S_arxiv_2603_03055.ProofHW.main'
