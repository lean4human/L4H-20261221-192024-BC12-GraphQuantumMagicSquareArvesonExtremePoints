import MagicExtension
import MagicOneDirection

namespace MagicSquare

open Matrix
open scoped ComplexOrder MatrixOrder

noncomputable def normalizedTrace (s : Nat) : Matrix (Fin s) (Fin s) ℂ →ₗ[ℝ] ℝ :=
  (s : ℝ)⁻¹ • (Complex.reCLM.toLinearMap.comp (Matrix.traceLinearMap _ ℝ ℂ))

theorem normalizedTrace_apply (s : Nat) (A : Matrix (Fin s) (Fin s) ℂ) :
    normalizedTrace s A = (A.trace.re) / s := by
  unfold normalizedTrace
  simp [div_eq_mul_inv, mul_comm]

theorem normalizedTrace_one {s : Nat} (hs : 0 < s) :
    normalizedTrace s 1 = 1 := by
  rw [normalizedTrace_apply, trace_one, Fintype.card_fin, Complex.natCast_re]
  exact div_self (by exact_mod_cast hs.ne')

theorem normalizedTrace_nonneg {s : Nat} {A : Matrix (Fin s) (Fin s) ℂ}
    (hA : A.PosSemidef) : 0 ≤ normalizedTrace s A := by
  rw [normalizedTrace_apply]
  exact div_nonneg (RCLike.nonneg_iff.mp hA.trace_nonneg).1 (by positivity)

theorem normalizedTrace_zero {s : Nat} (hs : 0 < s) {A : Matrix (Fin s) (Fin s) ℂ}
    (hA : A.PosSemidef) (hzero : normalizedTrace s A = 0) : A = 0 := by
  rw [normalizedTrace_apply] at hzero
  have hreal := (div_eq_zero_iff.mp hzero).resolve_right (by exact_mod_cast hs.ne')
  have him := (RCLike.nonneg_iff.mp hA.trace_nonneg).2
  exact hA.trace_eq_zero_iff.mp (Complex.ext hreal him)

theorem simultaneous_scale {n s : Nat} (hs : 0 < s) {N : Neighbors n} {X : Blocks n s}
    (hX : Feasible N X) (v : Fin n → Fin n → Fin s → ℂ) :
    ∃ t : ℝ, 0 < t ∧ ∀ i j, t ^ 2 * (star (v i j) ⬝ᵥ X i j *ᵥ v i j).re
      ≤ normalizedTrace s (X i j) := by
  let c i j := normalizedTrace s (X i j)
  let q i j := (star (v i j) ⬝ᵥ X i j *ᵥ v i j).re
  let r i j := q i j / c i j
  let R := ∑ i, ∑ j, r i j
  have hc i j : 0 ≤ c i j := normalizedTrace_nonneg (hX.1 i j)
  have hq i j : 0 ≤ q i j := (hX.1 i j).re_dotProduct_nonneg _
  have hr i j : 0 ≤ r i j := div_nonneg (hq i j) (hc i j)
  have hR : 0 ≤ R := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hr i j
  have hR1 : 0 < 1 + R := by linarith
  let t := (Real.sqrt (1 + R))⁻¹
  refine ⟨t, inv_pos.mpr (Real.sqrt_pos_of_pos hR1), ?_⟩
  intro i j
  change t ^ 2 * q i j ≤ c i j
  by_cases h0 : c i j = 0
  · have hx : X i j = 0 := normalizedTrace_zero hs (hX.1 i j) h0
    simp [q, hx, h0]
  · have hc' : 0 < c i j := lt_of_le_of_ne (hc i j) (Ne.symm h0)
    have hsum : r i j ≤ R := by
      exact (Finset.single_le_sum (fun j _ => hr i j) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => hr i j) (Finset.mem_univ i))
    have hrr : q i j ≤ (1 + R) * c i j := by
      rw [← div_le_iff₀ hc']
      exact hsum.trans (by linarith)
    change ((Real.sqrt (1 + R))⁻¹) ^ 2 * q i j ≤ c i j
    rw [inv_pow, Real.sq_sqrt hR1.le, ← div_eq_inv_mul, div_le_iff₀ hR1]
    simpa only [mul_comm] using hrr

def extendBlock {s : Nat} (A : Matrix (Fin s) (Fin s) ℂ) (b : Fin s → ℂ) (c : ℝ) :
    Matrix (Fin (s + 1)) (Fin (s + 1)) ℂ :=
  let block := fromBlocks A (fun i (_ : Fin 1) => b i) (fun (_ : Fin 1) i => star (b i))
    (fun _ _ => (c : ℂ))
  block.submatrix finSumFinEquiv.symm finSumFinEquiv.symm

theorem extendBlock_top {s : Nat} (A : Matrix (Fin s) (Fin s) ℂ) (b : Fin s → ℂ)
    (c : ℝ) (i j : Fin s) :
    extendBlock A b c (Fin.castAdd 1 i) (Fin.castAdd 1 j) = A i j := by
  rw [← finSumFinEquiv_apply_left i, ← finSumFinEquiv_apply_left j]
  simp [extendBlock, fromBlocks]

theorem extendBlock_cross {s : Nat} (A : Matrix (Fin s) (Fin s) ℂ) (b : Fin s → ℂ)
    (c : ℝ) (i : Fin s) (j : Fin 1) :
    extendBlock A b c (Fin.castAdd 1 i) (Fin.natAdd s j) = b i := by
  rw [← finSumFinEquiv_apply_left i, ← finSumFinEquiv_apply_right j]
  simp [extendBlock, fromBlocks]

theorem extendBlock_sum {s : Nat} {α : Type*} (S : Finset α)
    (A : α → Matrix (Fin s) (Fin s) ℂ) (b : α → Fin s → ℂ) (c : α → ℝ) :
    (∑ k ∈ S, extendBlock (A k) (b k) (c k)) =
      extendBlock (∑ k ∈ S, A k) (∑ k ∈ S, b k) (∑ k ∈ S, c k) := by
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  cases i <;> cases j <;>
    simp [extendBlock, fromBlocks, Matrix.sum_apply, Finset.sum_apply]

theorem extendBlock_one (s : Nat) :
    extendBlock (1 : Matrix (Fin s) (Fin s) ℂ) 0 1 = 1 := by
  have h : (fun _ _ : Fin 1 => ((1 : ℝ) : ℂ)) = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    funext i j
    have he : i = j := Subsingleton.elim _ _
    subst j
    rw [Matrix.one_apply_eq]
    norm_num
  unfold extendBlock
  dsimp only []
  rw [h]
  have htop : (fun (i : Fin s) (_ : Fin 1) => (0 : Fin s → ℂ) i) = (0 : Matrix (Fin s) (Fin 1) ℂ) := rfl
  have hbottom : (fun (_ : Fin 1) (i : Fin s) => star ((0 : Fin s → ℂ) i)) = (0 : Matrix (Fin 1) (Fin s) ℂ) := by
    funext i j
    simp
  rw [htop, hbottom]
  rw [fromBlocks_one]
  exact Matrix.submatrix_one_equiv _

theorem trivial_of_extreme {n s : Nat} (hs : 0 < s) {N : Neighbors n} {X : Blocks n s}
    (hX : Feasible N X) (h : Extreme N X) : Trivial N X := by
  classical
  intro β hβ hrow hcol hgraph i j
  choose v hv using hβ
  obtain ⟨t, ht, hscale⟩ := simultaneous_scale hs hX v
  let b (i j : Fin n) : Fin s → ℂ := (t : ℂ) • β i j
  let c i j := normalizedTrace s (X i j)
  let Y i j := extendBlock (X i j) (b i j) (c i j)
  have hpositive (i j : Fin n) : (Y i j).PosSemidef := by
    have hps := scaled_one_block (hX.1 i j) (v i j) t (c i j) (hscale i j)
    rw [hv i j] at hps
    exact hps.submatrix finSumFinEquiv.symm
  have hcRow (i : Fin n) : ∑ k, c i k = 1 := by
    simp only [c, ← map_sum, hX.2.1 i, normalizedTrace_one hs]
  have hcCol (j : Fin n) : ∑ k, c k j = 1 := by
    simp only [c, ← map_sum, hX.2.2.1 j, normalizedTrace_one hs]
  have hcGraph (i j : Fin n) : (N j).sum (fun k => c i k) = (N i).sum (fun k => c k j) := by
    simp only [c, ← map_sum, hX.2.2.2 i j]
  have hbRow (i : Fin n) : ∑ k, b i k = 0 := by
    simp only [b, ← Finset.smul_sum, hrow i, smul_zero]
  have hbCol (j : Fin n) : ∑ k, b k j = 0 := by
    simp only [b, ← Finset.smul_sum, hcol j, smul_zero]
  have hbGraph (i j : Fin n) : (N j).sum (fun k => b i k) = (N i).sum (fun k => b k j) := by
    simp only [b, ← Finset.smul_sum, hgraph i j]
  have hFeasible : Feasible N Y := by
    refine ⟨hpositive, ?_, ?_, ?_⟩
    · intro i
      simp only [Y, extendBlock_sum, hX.2.1 i, hbRow i, hcRow i, extendBlock_one]
    · intro j
      simp only [Y, extendBlock_sum, hX.2.2.1 j, hbCol j, hcCol j, extendBlock_one]
    · intro i j
      simp only [Y, extendBlock_sum, hX.2.2.2 i j, hbGraph i j, hcGraph i j]
  have hupper (i j : Fin n) (a b : Fin s) : Y i j (Fin.castAdd 1 a) (Fin.castAdd 1 b) = X i j a b :=
    extendBlock_top _ _ _ _ _
  funext a
  have hzero := h 1 (by decide) Y hFeasible hupper i j a (0 : Fin 1)
  change Y i j (Fin.castAdd 1 a) (Fin.natAdd s 0) = 0 at hzero
  have hb0 : b i j a = 0 := (extendBlock_cross _ _ _ _ _).symm.trans hzero
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  exact (mul_eq_zero.mp hb0).resolve_left ht'

end MagicSquare
