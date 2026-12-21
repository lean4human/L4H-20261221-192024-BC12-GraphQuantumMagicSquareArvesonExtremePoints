import Target
import MagicOtherDirection

open Matrix

def MagicSquare.RawFeasible {n s : Nat} (N : MagicSquare.Neighbors n) (X : MagicSquare.Blocks n s) : Prop :=
  (∀ i j a b, star (X i j b a) = X i j a b) ∧
  (∀ i j (v : Fin s → ℂ), 0 ≤ (∑ a, star (v a) * (X i j *ᵥ v) a).re) ∧
  (∀ i, ∑ j, X i j = 1) ∧
  (∀ j, ∑ i, X i j = 1) ∧
  (∀ i j, (N j).sum (fun k => X i k) = (N i).sum (fun k => X k j))

theorem MagicSquare.rawFeasible_iff {n s : Nat} (N : MagicSquare.Neighbors n)
    (X : MagicSquare.Blocks n s) : MagicSquare.RawFeasible N X ↔ MagicSquare.Feasible N X := by
  constructor
  · rintro ⟨hh, hp, hr, hc, hg⟩
    exact ⟨fun i j => MagicSquare.posSemidef_of_entries (hh i j) (hp i j), hr, hc, hg⟩
  · rintro ⟨hp, hr, hc, hg⟩
    exact ⟨fun i j => (MagicSquare.posSemidef_entries (hp i j)).1,
      fun i j => (MagicSquare.posSemidef_entries (hp i j)).2, hr, hc, hg⟩

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro n graph adjacencyDecidable
  dsimp only
  let _ : DecidableRel graph.Adj := adjacencyDecidable
  let N : MagicSquare.Neighbors n := fun j => Finset.univ.filter (fun k => graph.Adj k j)
  intro s hs X hX
  change MagicSquare.RawFeasible N X at hX
  change (∀ e : Nat, 0 < e → ∀ Y : MagicSquare.Blocks n (s + e),
      MagicSquare.RawFeasible N Y →
      (∀ i j (a b : Fin s), Y i j (Fin.castAdd e a) (Fin.castAdd e b) = X i j a b) →
      ∀ i j (a : Fin s) (b : Fin e), Y i j (Fin.castAdd e a) (Fin.natAdd s b) = 0) ↔
      MagicSquare.Trivial N X
  constructor
  · intro h
    exact MagicSquare.trivial_of_extreme hs ((MagicSquare.rawFeasible_iff N X).mp hX)
      (fun e he Y hY => h e he Y ((MagicSquare.rawFeasible_iff N Y).mpr hY))
  · intro h e he Y hY
    exact MagicSquare.extreme_of_trivial h e he Y ((MagicSquare.rawFeasible_iff N Y).mp hY)
