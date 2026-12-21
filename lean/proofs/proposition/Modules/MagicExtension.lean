import MagicPSD

namespace MagicSquare

open Matrix
open scoped ComplexOrder MatrixOrder

theorem posSemidef_blockDiag {d e : Type*} [Fintype d] [Fintype e]
    {A : Matrix d d ℂ} {D : Matrix e e ℂ} (hA : A.PosSemidef) (hD : D.PosSemidef) :
    (fromBlocks A 0 0 D).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, hA.1.eq, hD.1.eq]
    simp
  · intro x
    rw [fromBlocks_mulVec]
    simp only [zero_mulVec, add_zero, zero_add, dotProduct, Fintype.sum_sum_type,
      Pi.star_apply, Sum.elim_inl, Sum.elim_inr]
    exact add_nonneg (hA.dotProduct_mulVec_nonneg (x ∘ Sum.inl))
      (hD.dotProduct_mulVec_nonneg (x ∘ Sum.inr))

theorem posSemidef_block_extension {d e : Type*} [Fintype d] [Fintype e]
    [DecidableEq d] [DecidableEq e] {A : Matrix d d ℂ}
    (hA : A.PosSemidef) (V : Matrix d e ℂ) (C : Matrix e e ℂ)
    (hC : (C - Vᴴ * A * V).PosSemidef) :
    (fromBlocks A (A * V) (A * V)ᴴ C).PosSemidef := by
  let T := fromBlocks (1 : Matrix d d ℂ) V 0 (1 : Matrix e e ℂ)
  have h := (posSemidef_blockDiag hA hC).conjTranspose_mul_mul_same T
  unfold T at h
  rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply] at h
  simp only [conjTranspose_one, conjTranspose_zero, one_mul, mul_one, Matrix.conjTranspose_mul, hA.1.eq] at h ⊢
  simpa [add_comm] using h

theorem scaled_one_block {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℂ} (hA : A.PosSemidef) (v : d → ℂ) (t c : ℝ)
    (nonneg : t ^ 2 * (star v ⬝ᵥ A *ᵥ v).re ≤ c) :
    (fromBlocks A (fun a (_ : Fin 1) => (t : ℂ) * (A *ᵥ v) a)
      (fun (_ : Fin 1) a => star ((t : ℂ) * (A *ᵥ v) a))
      (fun (_ _ : Fin 1) => (c : ℂ))).PosSemidef := by
  let V : Matrix d (Fin 1) ℂ := fun a _ => (t : ℂ) * v a
  have hv (a : d) (b : Fin 1) :
      (A * V) a b = (t : ℂ) * (A *ᵥ v) a := by
    simp only [Matrix.mulVec, dotProduct, V, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hreal : (star v ⬝ᵥ A *ᵥ v).im = 0 :=
    (RCLike.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg v)).2
  have hq (a b : Fin 1) : (Vᴴ * A * V) a b = (t : ℂ)^2 * (star v ⬝ᵥ A *ᵥ v) := by
    rw [Matrix.mul_assoc Vᴴ A V, Matrix.mul_apply]
    simp_rw [hv]
    change (∑ i, star ((t : ℂ) * v i) * ((t : ℂ) * (A *ᵥ v) i)) = _
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal, dotProduct, Finset.mul_sum,
      Pi.star_apply]
    apply Finset.sum_congr rfl
    intro i _
    ring
  let C : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of (fun _ _ => (c : ℂ))
  have hC : (C - Vᴴ * A * V).PosSemidef := by
    have he : C - Vᴴ * A * V =
        Matrix.diagonal (fun _ : Fin 1 => (c : ℂ) - (t : ℂ)^2 * (star v ⬝ᵥ A *ᵥ v)) := by
      ext a b
      have hab : a = b := Subsingleton.elim a b
      subst b
      simp only [Matrix.sub_apply, hq, Matrix.diagonal_apply_eq, C, Matrix.of_apply]
    rw [he, Matrix.posSemidef_diagonal_iff]
    intro j
    apply RCLike.nonneg_iff.mpr
    change 0 ≤ ((c : ℂ) - (t : ℂ)^2 * (star v ⬝ᵥ A *ᵥ v)).re ∧
      ((c : ℂ) - (t : ℂ)^2 * (star v ⬝ᵥ A *ᵥ v)).im = 0
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      ← Complex.ofReal_pow, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hreal, mul_zero, zero_mul, add_zero, sub_zero]
    exact ⟨sub_nonneg.mpr nonneg, trivial⟩
  have h := posSemidef_block_extension hA V C hC
  have eq : A * V = (fun a (_ : Fin 1) => (t : ℂ) * (A *ᵥ v) a) := Matrix.ext hv
  rwa [eq] at h

end MagicSquare
