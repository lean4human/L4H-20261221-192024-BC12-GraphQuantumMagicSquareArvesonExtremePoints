import Mathlib

namespace MagicSquare

open Matrix
open scoped ComplexOrder MatrixOrder

theorem posSemidef_of_entries {d : Type*} [Fintype d] {A : Matrix d d ℂ}
    (hherm : ∀ a b, star (A b a) = A a b)
    (hpos : ∀ v : d → ℂ, 0 ≤ (∑ a, star (v a) * (A *ᵥ v) a).re) :
    A.PosSemidef := by
  have hA : A.IsHermitian := by
    funext a b
    exact hherm a b
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hA
  intro v
  apply RCLike.nonneg_iff.mpr
  refine ⟨hpos v, ?_⟩
  have hreal := hA.star_dotProduct_mulVec_comm v v
  change (star (star v ⬝ᵥ A *ᵥ v) : ℂ) = _ at hreal
  have him := congrArg Complex.im hreal
  simp at him
  change (star v ⬝ᵥ A *ᵥ v).im = 0
  linarith

theorem posSemidef_entries {d : Type*} [Fintype d] {A : Matrix d d ℂ}
    (h : A.PosSemidef) :
    (∀ a b, star (A b a) = A a b) ∧
    (∀ v : d → ℂ, 0 ≤ (∑ a, star (v a) * (A *ᵥ v) a).re) := by
  exact ⟨fun a b => congr_fun (congr_fun h.1.eq a) b, h.re_dotProduct_nonneg⟩

theorem range_of_ortho_kernel {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℂ} (hA : A.IsHermitian) (b : d → ℂ)
    (h : ∀ v, A *ᵥ v = 0 → star v ⬝ᵥ b = 0) : ∃ v, A *ᵥ v = b := by
  let f := Matrix.toEuclideanLin A
  have hadj : f.adjoint = f := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hA.eq]
  have ho : (WithLp.toLp 2 b : EuclideanSpace ℂ d) ∈ (LinearMap.ker f)ᗮ := by
    apply (Submodule.mem_orthogonal _ _).mpr
    intro v hv
    have hv' : A *ᵥ WithLp.ofLp v = 0 := by
      simpa [f, Matrix.toEuclideanLin] using congrArg WithLp.ofLp (LinearMap.mem_ker.mp hv)
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simpa only [WithLp.ofLp_toLp, dotProduct_comm] using h _ hv'
  rw [LinearMap.orthogonal_ker, hadj] at ho
  obtain ⟨v, hv⟩ := LinearMap.mem_range.mp ho
  exact ⟨WithLp.ofLp v,
    by simpa [f, Matrix.toEuclideanLin] using congrArg WithLp.ofLp hv⟩

theorem block_cross_range {d e : Type*} [Fintype d] [Fintype e] [DecidableEq d]
    {A : Matrix d d ℂ} {B : Matrix d e ℂ} {C : Matrix e e ℂ}
    (hA : A.IsHermitian) (hY : (fromBlocks A B Bᴴ C).PosSemidef) (j : e) :
    ∃ v, A *ᵥ v = fun a => B a j := by
  apply range_of_ortho_kernel hA
  intro v hv
  let w : d ⊕ e → ℂ := Sum.elim v 0
  have hmul : fromBlocks A B Bᴴ C *ᵥ w = Sum.elim (0 : d → ℂ) (Bᴴ *ᵥ v) := by
    rw [Matrix.fromBlocks_mulVec]
    change Sum.elim (A *ᵥ v + B *ᵥ (0 : e → ℂ)) (Bᴴ *ᵥ v + C *ᵥ (0 : e → ℂ)) = _
    simp [hv]
  have h0 : star w ⬝ᵥ (fromBlocks A B Bᴴ C *ᵥ w) = 0 := by
    rw [hmul]
    simp [dotProduct, Fintype.sum_sum_type, w]
  have hz := hY.dotProduct_mulVec_zero_iff.mp h0
  rw [hmul] at hz
  have hj : (Bᴴ *ᵥ v) j = 0 := congrFun hz (Sum.inr j)
  have hstar := congrArg star hj
  simpa [dotProduct, Matrix.mulVec, Matrix.conjTranspose, mul_comm] using hstar

end MagicSquare
