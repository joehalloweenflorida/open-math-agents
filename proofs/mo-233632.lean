import OMAStatements.S_mo_233632
import Mathlib

-- Problem: Complexity of $\mathbb{Z}^n$ tilings
-- Upstream: formal-conjectures statements/mo-233632.lean:0 (declaration OMA.S_mo_233632.main)
-- Credit: @joehalloweenflorida (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.


namespace OMA.S_mo_233632.ProofTile

open OMA.S_mo_233632 Matrix

variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)

/-- The lattice `A ℤ^n` as a `ℤ`-submodule. -/
abbrev lat : Submodule ℤ (Fin n → ℤ) := LinearMap.range (Matrix.toLin' A)

theorem mem_lat {x : Fin n → ℤ} : x ∈ lat A ↔ x ∈ Set.range A.mulVec := by
  simp [lat, LinearMap.mem_range, Matrix.toLin'_apply]

/-- The index of `A ℤ^n` in `ℤ^n` is `|det A|`. -/
theorem card_quot (hA : A.det ≠ 0) : Nat.card ((Fin n → ℤ) ⧸ lat A) = A.det.natAbs := by
  have hinj : Function.Injective (Matrix.toLin' A) := by
    intro x y hxy
    simp only [Matrix.toLin'_apply] at hxy
    have h0 : A *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
    exact sub_eq_zero.1 (Matrix.eq_zero_of_mulVec_eq_zero hA h0)
  let e := LinearEquiv.ofInjective (Matrix.toLin' A) hinj
  rw [← Submodule.natAbs_det_equiv (lat A) e, ← LinearMap.det_toLin' A]
  congr 2

end OMA.S_mo_233632.ProofTile

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_233632.main := by
  classical
  intro n A T hA
  set Q := (Fin n → ℤ) ⧸ OMA.S_mo_233632.ProofTile.lat A
  have hcard := OMA.S_mo_233632.ProofTile.card_quot A hA
  have hfin : Finite Q :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact Int.natAbs_ne_zero.2 hA)
  letI : Fintype Q := Fintype.ofFinite Q
  let f : T → Q := fun u => Submodule.Quotient.mk (u : Fin n → ℤ)
  have hmk : ∀ x y : Fin n → ℤ, (Submodule.Quotient.mk x : Q) = Submodule.Quotient.mk y ↔
      x - y ∈ Set.range A.mulVec := fun x y => by
    rw [Submodule.Quotient.eq, OMA.S_mo_233632.ProofTile.mem_lat]
  have hi : (∀ l₁ ∈ Set.range A.mulVec, ∀ l₂ ∈ Set.range A.mulVec, l₁ ≠ l₂ →
      ∀ u ∈ T, ∀ v ∈ T, u + l₁ ≠ v + l₂) ↔
      (∀ u ∈ T, ∀ v ∈ T, u ≠ v → u - v ∉ Set.range A.mulVec) := by
    constructor
    · rintro h u hu v hv huv ⟨x, hx⟩
      refine h 0 ⟨0, Matrix.mulVec_zero A⟩ (A *ᵥ x) ⟨x, rfl⟩ ?_ u hu v hv ?_
      · rw [hx]
        intro h0
        exact huv (sub_eq_zero.1 h0.symm)
      · rw [hx]
        abel
    · rintro h l₁ ⟨x₁, rfl⟩ l₂ ⟨x₂, rfl⟩ hl u hu v hv heq
      by_cases huv : u = v
      · subst huv
        exact hl (add_left_cancel heq)
      · refine h u hu v hv huv ⟨x₂ - x₁, ?_⟩
        rw [Matrix.mulVec_sub]
        linear_combination (-1 : ℤ) • heq
  have hinj : (∀ u ∈ T, ∀ v ∈ T, u ≠ v → u - v ∉ Set.range A.mulVec) ↔ Function.Injective f := by
    constructor
    · rintro h ⟨u, hu⟩ ⟨v, hv⟩ huv
      by_contra hne
      exact h u hu v hv (fun e => hne (Subtype.ext e)) ((hmk u v).1 huv)
    · intro h u hu v hv huv hmem
      exact huv (congrArg Subtype.val (h (a₁ := ⟨u, hu⟩) (a₂ := ⟨v, hv⟩) ((hmk u v).2 hmem)))
  have hii : (∀ z : Fin n → ℤ, ∃ u ∈ T, ∃ l ∈ Set.range A.mulVec, z = u + l) ↔
      Function.Surjective f := by
    constructor
    · intro h q
      induction q using Submodule.Quotient.induction_on with
      | H z =>
        obtain ⟨u, hu, l, ⟨x, rfl⟩, rfl⟩ := h z
        refine ⟨⟨u, hu⟩, (hmk _ _).2 ⟨-x, ?_⟩⟩
        rw [Matrix.mulVec_neg]
        abel
    · intro h z
      obtain ⟨⟨u, hu⟩, hfu⟩ := h (Submodule.Quotient.mk z)
      obtain ⟨x, hx⟩ := (hmk u z).1 hfu
      refine ⟨u, hu, A *ᵥ (-x), ⟨-x, rfl⟩, ?_⟩
      rw [Matrix.mulVec_neg, hx]
      abel
  have hcT : Fintype.card T = T.card := Fintype.card_coe T
  have hcQ : Fintype.card Q = A.det.natAbs := by rw [← Nat.card_eq_fintype_card]; exact hcard
  unfold OMA.S_mo_233632.IsTile
  rw [hi, hii, hinj]
  constructor
  · rintro ⟨hI, hS⟩
    refine ⟨?_, hI⟩
    rw [← hcT, ← hcQ]
    exact ((Fintype.bijective_iff_injective_and_card f).1 ⟨hI, hS⟩).2
  · rintro ⟨hc, hI⟩
    refine ⟨hI, ((Fintype.bijective_iff_injective_and_card f).2 ⟨hI, ?_⟩).2⟩
    rw [hcT, hcQ, hc]

