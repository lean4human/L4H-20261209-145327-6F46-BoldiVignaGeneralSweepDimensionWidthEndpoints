import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Find
import Mathlib.Order.Antichain
import Mathlib.Order.Lattice.Nat

/-- An interval is any order-convex subset of the given partial order. -/
def BoldiVignaSweep.IsInterval {α : Type} [PartialOrder α] (I : Set α) : Prop :=
  ∀ ⦃a⦄, a ∈ I → ∀ ⦃b⦄, b ∈ I → ∀ ⦃z⦄, a ≤ z → z ≤ b → z ∈ I

/-- Existence of a k-tuple of linear orders separating every interval from each outside point. -/
def BoldiVignaSweep.HasSweep (α : Type) [PartialOrder α] (k : ℕ) : Prop :=
  ∃ orders : Fin k → α → α → Prop,
    (∀ i, IsLinearOrder α (orders i)) ∧
    (∀ I : Set α, IsInterval I → ∀ y, y ∉ I → ∃ i, ∀ x ∈ I, orders i y x)

/-- The least size of a sweep system, with a default for carriers without a finite sweep. -/
noncomputable def BoldiVignaSweep.sweepDimension (α : Type) [PartialOrder α] : ℕ := by
  classical
  exact if h : ∃ k, HasSweep α k then Nat.find h else 0

/-- A finite subset with no strict three-element chain. -/
def BoldiVignaSweep.ThreeChainFree {α : Type} [PartialOrder α] (S : Finset α) : Prop :=
  ∀ ⦃a b c : α⦄, a ∈ S → b ∈ S → c ∈ S → ¬(a < b ∧ b < c)

/-- The largest cardinality of a three-chain-free subset. -/
noncomputable def BoldiVignaSweep.theta (α : Type) [Fintype α] [DecidableEq α]
    [PartialOrder α] : ℕ := by
  classical
  let candidates := (Finset.univ : Finset α).powerset.filter ThreeChainFree
  exact (candidates.image Finset.card).max' (by
    have hmem : (∅ : Finset α) ∈ candidates := by simp [candidates, ThreeChainFree]
    exact ⟨0, Finset.mem_image.mpr ⟨∅, hmem, rfl⟩⟩)

open Classical in
/-- The largest cardinality of an antichain. -/
noncomputable def BoldiVignaSweep.width (α : Type) [Fintype α] [PartialOrder α] : ℕ :=
  ((Finset.univ : Finset α).powerset).sup fun S =>
    if IsAntichain (· ≤ ·) (S : Set α) then S.card else 0

open BoldiVignaSweep in
/-- The sweep-dimension formula and both width equality cases for finite posets. -/
def wishpool_target_prop : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] [PartialOrder α],
    2 ≤ Fintype.card α →
      sweepDimension α = theta α ∧
      (sweepDimension α = max 2 (width α) ↔
        IsChain (· ≤ ·) (Set.univ : Set α) ∨
        IsAntichain (· ≤ ·) (Set.univ : Set α)) ∧
      (sweepDimension α = 2 * width α ↔
        ∃ A B : Finset α, IsAntichain (· ≤ ·) (A : Set α) ∧
          IsAntichain (· ≤ ·) (B : Set α) ∧ Disjoint A B ∧
          A.card = width α ∧ B.card = width α)
