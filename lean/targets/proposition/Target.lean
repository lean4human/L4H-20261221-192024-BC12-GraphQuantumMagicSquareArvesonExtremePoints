import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (graph : SimpleGraph (Fin n)) (adjacencyDecidable : DecidableRel graph.Adj),
    letI : DecidableRel graph.Adj := adjacencyDecidable
    let neighbors : Fin n → Finset (Fin n) :=
      fun j => Finset.univ.filter (fun k => graph.Adj k j)
    let isGraphMagic :=
      fun (level : ℕ) (blocks : Fin n → Fin n → Matrix (Fin level) (Fin level) ℂ) =>
        (∀ i j a b, star (blocks i j b a) = blocks i j a b) ∧
        (∀ i j (v : Fin level → ℂ),
          0 ≤ (Finset.univ.sum
            (fun a => star (v a) * Matrix.mulVec (blocks i j) v a)).re) ∧
        (∀ i, Finset.univ.sum (fun k => blocks i k) = 1) ∧
        (∀ j, Finset.univ.sum (fun k => blocks k j) = 1) ∧
        (∀ i j, (neighbors j).sum (fun k => blocks i k) =
          (neighbors i).sum (fun k => blocks k j))
    ∀ (size : ℕ), 0 < size →
      ∀ (X : Fin n → Fin n → Matrix (Fin size) (Fin size) ℂ),
        isGraphMagic size X →
          ((∀ (extra : ℕ), 0 < extra →
            ∀ (Y : Fin n → Fin n → Matrix (Fin (size + extra)) (Fin (size + extra)) ℂ),
              isGraphMagic (size + extra) Y →
              (∀ i j (a b : Fin size),
                Y i j (Fin.castAdd extra a) (Fin.castAdd extra b) = X i j a b) →
              ∀ i j (a : Fin size) (b : Fin extra),
                Y i j (Fin.castAdd extra a) (Fin.natAdd size b) = 0) ↔
          (∀ (β : Fin n → Fin n → Fin size → ℂ),
            (∀ i j, ∃ v : Fin size → ℂ, Matrix.mulVec (X i j) v = β i j) →
            (∀ i, Finset.univ.sum (fun k => β i k) = 0) →
            (∀ j, Finset.univ.sum (fun k => β k j) = 0) →
            (∀ i j, (neighbors j).sum (fun k => β i k) =
              (neighbors i).sum (fun k => β k j)) →
            ∀ i j, β i j = 0))
