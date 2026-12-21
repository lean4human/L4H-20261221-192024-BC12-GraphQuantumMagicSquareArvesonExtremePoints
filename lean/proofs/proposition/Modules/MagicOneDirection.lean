import MagicPSD

namespace MagicSquare

open Matrix
open scoped ComplexOrder MatrixOrder

abbrev Blocks (n s : Nat) := Fin n → Fin n → Matrix (Fin s) (Fin s) ℂ
abbrev Neighbors (n : Nat) := Fin n → Finset (Fin n)

def Feasible {n s : Nat} (N : Neighbors n) (X : Blocks n s) : Prop :=
  (∀ i j, (X i j).PosSemidef) ∧
  (∀ i, ∑ j, X i j = 1) ∧
  (∀ j, ∑ i, X i j = 1) ∧
  (∀ i j, (N j).sum (fun k => X i k) = (N i).sum (fun k => X k j))

def Extreme {n s : Nat} (N : Neighbors n) (X : Blocks n s) : Prop :=
  ∀ (extra : Nat), 0 < extra →
    ∀ Y : Blocks n (s + extra), Feasible N Y →
      (∀ i j (a b : Fin s),
        Y i j (Fin.castAdd extra a) (Fin.castAdd extra b) = X i j a b) →
      ∀ i j (a : Fin s) (b : Fin extra),
        Y i j (Fin.castAdd extra a) (Fin.natAdd s b) = 0

def Trivial {n s : Nat} (N : Neighbors n) (X : Blocks n s) : Prop :=
  ∀ (β : Fin n → Fin n → Fin s → ℂ),
    (∀ i j, ∃ v : Fin s → ℂ, (X i j) *ᵥ v = β i j) →
    (∀ i, ∑ k, β i k = 0) →
    (∀ j, ∑ k, β k j = 0) →
    (∀ i j, (N j).sum (fun k => β i k) = (N i).sum (fun k => β k j)) →
    ∀ i j, β i j = 0

def cross {s e : Nat} (Y : Matrix (Fin (s + e)) (Fin (s + e)) ℂ)
    (b : Fin e) : Fin s → ℂ := fun a => Y (Fin.castAdd e a) (Fin.natAdd s b)

theorem cross_in_range {s e : Nat}
    {X : Matrix (Fin s) (Fin s) ℂ} {Y : Matrix (Fin (s + e)) (Fin (s + e)) ℂ}
    (hY : Y.PosSemidef)
    (hupper : ∀ a b : Fin s, Y (Fin.castAdd e a) (Fin.castAdd e b) = X a b)
    (b : Fin e) : ∃ v, X *ᵥ v = cross Y b := by
  let B : Matrix (Fin s) (Fin e) ℂ := Matrix.of fun a b => cross Y b a
  let C : Matrix (Fin e) (Fin e) ℂ := Y.submatrix (Fin.natAdd s) (Fin.natAdd s)
  have hblocks : fromBlocks X B Bᴴ C = Y.submatrix finSumFinEquiv finSumFinEquiv := by
    ext a b
    cases a <;> cases b
    · simpa only [fromBlocks_apply₁₁, submatrix_apply, finSumFinEquiv_apply_left] using
        (hupper _ _).symm
    · rfl
    · simp only [fromBlocks_apply₂₁, conjTranspose_apply, B, Matrix.of_apply, cross,
        submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
      exact congr_fun (congr_fun hY.1.eq _) _
    · rfl
  have hX : X.IsHermitian := by
    have hh := (hY.submatrix (Fin.castAdd e)).1
    have hEq : Y.submatrix (Fin.castAdd e) (Fin.castAdd e) = X := Matrix.ext hupper
    rwa [hEq] at hh
  exact block_cross_range hX (hblocks ▸ hY.submatrix _ : (fromBlocks X B Bᴴ C).PosSemidef) b

theorem extreme_of_trivial {n s : Nat} {N : Neighbors n} {X : Blocks n s}
    (h : Trivial N X) : Extreme N X := by
  intro extra _ Y hY hupper i j a b
  let β i j := cross (Y i j) b
  have hβ i j := cross_in_range (hY.1 i j) (hupper i j) b
  have hzero : (1 : Matrix (Fin (s + extra)) (Fin (s + extra)) ℂ)
      (Fin.castAdd extra a) (Fin.natAdd s b) = 0 := by
    apply Matrix.one_apply_ne
    intro he
    have hEq := congrArg Fin.val he
    have ha := a.isLt
    simp at hEq
    omega
  have hnotEq (a : Fin s) : Fin.castAdd extra a ≠ Fin.natAdd s b := by
    intro he
    have hEq := congrArg Fin.val he
    have ha := a.isLt
    simp at hEq
    omega
  have hrow (i : Fin n) : ∑ k, β i k = 0 := by
    funext a
    have hv := congr_fun (congr_fun (hY.2.1 i) (Fin.castAdd extra a)) (Fin.natAdd s b)
    simpa [β, cross, Finset.sum_apply, Matrix.sum_apply, Matrix.one_apply_ne (hnotEq a)] using hv
  have hcol (j : Fin n) : ∑ k, β k j = 0 := by
    funext a
    have hv := congr_fun (congr_fun (hY.2.2.1 j) (Fin.castAdd extra a)) (Fin.natAdd s b)
    simpa [β, cross, Finset.sum_apply, Matrix.sum_apply, Matrix.one_apply_ne (hnotEq a)] using hv
  have hgraph (i j : Fin n) : (N j).sum (fun k => β i k) = (N i).sum (fun k => β k j) := by
    funext a
    have hv := congr_fun (congr_fun (hY.2.2.2 i j) (Fin.castAdd extra a)) (Fin.natAdd s b)
    simpa [β, cross, Finset.sum_apply, Matrix.sum_apply] using hv
  exact congrFun (h β hβ hrow hcol hgraph i j) a

end MagicSquare
