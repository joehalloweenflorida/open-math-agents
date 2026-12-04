import OMAStatements.S_arxiv_1905_07554

-- Problem: The Lie algebra of classical mechanics
-- Upstream: formal-conjectures statements/arxiv-1905.07554.lean:0 (declaration OMA.S_arxiv_1905_07554.main)
-- Credit: @joehalloweenflorida (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.


namespace OMA.S_arxiv_1905_07554.ProofLie

/-- After `k ≤ n` degree-zero brackets, an element of degree `n` has degree `n - k`. -/
theorem foldr_mem {L : Type*} [LieRing L] [LieAlgebra ℝ L] (G : ℕ → Submodule ℝ L)
    (hG : ∀ m n : ℕ, (0 < m ∨ 0 < n) → ∀ x ∈ G m, ∀ y ∈ G n, ⁅x, y⁆ ∈ G (m + n - 1))
    (n : ℕ) (y : L) (hy : y ∈ G n) :
    ∀ xs : List L, xs.length ≤ n → (∀ x ∈ xs, x ∈ G 0) →
      xs.foldr (fun x z => ⁅x, z⁆) y ∈ G (n - xs.length) := by
  intro xs
  induction xs with
  | nil => intro _ _; simpa using hy
  | cons x tl ih =>
    intro hlen hxs
    simp only [List.length_cons] at hlen ⊢
    have hz := ih (by omega) (fun a ha => hxs a (List.mem_cons_of_mem _ ha))
    have h := hG 0 (n - tl.length) (Or.inr (by omega)) x (hxs x List.mem_cons_self) _ hz
    simp only [List.foldr_cons]
    have e : 0 + (n - tl.length) - 1 = n - (tl.length + 1) := by omega
    rw [e] at h
    exact h

end OMA.S_arxiv_1905_07554.ProofLie

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_07554.main := by
  intro L _ _ G _ hG h0 n xs hlen hxs y hy
  cases xs with
  | nil => simp at hlen
  | cons x tl =>
    simp only [List.length_cons] at hlen
    have hz := OMA.S_arxiv_1905_07554.ProofLie.foldr_mem G hG n y hy tl (by omega)
      (fun a ha => hxs a (List.mem_cons_of_mem _ ha))
    rw [show n - tl.length = 0 by omega] at hz
    simp only [List.foldr_cons]
    exact h0 x (hxs x List.mem_cons_self) _ hz

