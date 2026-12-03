/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import LargePrimeGaps.Section3.Lemma31

/-!
# Lemma 3.2: integrality of the rational interpolation determinant

For integers `v_i`, `a_i` (`N = r₀ + r₁` rows) the rational interpolation determinant is
`Δ = det [v_i ^ α (α < r₀) | a_i v_i ^ γ (γ < r₁)]` (`ratMat` with blocks indexed by a sum type,
`rmat` with rows and columns `Fin (r₀ + r₁)`).

* `det_ratMat_eq`: `Δ = sf(r₀ - 1) sf(r₁ - 1) det [C(v_i, α) | a_i C(v_i, γ)]`: right
  multiplication by the unitriangular matrix of coefficients of the falling factorials turns
  `x ^ α` into `α! C(x, α)`.
* `sf_mul_sf_dvd_det_ratMat`: `G = sf(r₀ - 1) sf(r₁ - 1)` divides `Δ`.
* `G_le_abs_det_rmat` (**Lemma 3.2**, in the form used by Theorem 3.3): if `Δ ≠ 0` then
  `G ≤ |Δ|`.
-/

namespace LargePrimeGaps

open Matrix

variable (d₀ d₁ : ℕ) (v a : Fin (d₀ + 1) ⊕ Fin (d₁ + 1) → ℤ)

/-- The rational interpolation matrix `[ v i ^ α | a i * v i ^ β ]`. -/
def ratMat : Matrix (Fin (d₀ + 1) ⊕ Fin (d₁ + 1)) (Fin (d₀ + 1) ⊕ Fin (d₁ + 1)) ℤ :=
  Matrix.of fun i j => Sum.elim (fun α : Fin (d₀ + 1) => v i ^ (α : ℕ))
    (fun β : Fin (d₁ + 1) => a i * v i ^ (β : ℕ)) j

/-- The same matrix in the integer-valued basis `C(x, α)`. -/
noncomputable def chooseMat :
    Matrix (Fin (d₀ + 1) ⊕ Fin (d₁ + 1)) (Fin (d₀ + 1) ⊕ Fin (d₁ + 1)) ℤ :=
  Matrix.of fun i j => Sum.elim (fun α : Fin (d₀ + 1) => Ring.choose (v i) (α : ℕ))
    (fun β : Fin (d₁ + 1) => a i * Ring.choose (v i) (β : ℕ)) j

/-- The diagonal of factorials. -/
def factDiag : Fin (d₀ + 1) ⊕ Fin (d₁ + 1) → ℤ :=
  Sum.elim (fun α : Fin (d₀ + 1) => (((α : ℕ).factorial : ℕ) : ℤ))
    (fun β : Fin (d₁ + 1) => (((β : ℕ).factorial : ℕ) : ℤ))

/-- Right multiplication by the block-diagonal matrix of falling-factorial coefficients turns
`ratMat` into `chooseMat` times the diagonal of factorials. -/
theorem ratMat_mul :
    ratMat d₀ d₁ v a * Matrix.fromBlocks (descCoeffMat d₀) 0 0 (descCoeffMat d₁) =
      chooseMat d₀ d₁ v a * Matrix.diagonal (factDiag d₀ d₁) := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.mul_apply, Fintype.sum_sum_type]
  rcases j with α | β
  · simp only [ratMat, chooseMat, factDiag, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, mul_zero,
      Finset.sum_const_zero, add_zero]
    rw [descCoeffMat_eval]
    ring
  · simp only [ratMat, chooseMat, factDiag, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero,
      Finset.sum_const_zero, zero_add]
    have h : ∀ β' : Fin (d₁ + 1), a i * v i ^ (β' : ℕ) * descCoeffMat d₁ β' β =
        a i * (v i ^ (β' : ℕ) * descCoeffMat d₁ β' β) := fun _ => by ring
    simp only [h]
    rw [← Finset.mul_sum, descCoeffMat_eval]
    ring

/-- The product of the factorial diagonal is `sf d₀ · sf d₁`. -/
theorem prod_factDiag : ∏ j, factDiag d₀ d₁ j = ((sf d₀ * sf d₁ : ℕ) : ℤ) := by
  rw [Fintype.prod_sum_type]
  simp only [factDiag, Sum.elim_inl, Sum.elim_inr, sf]
  push_cast
  rw [Fin.prod_univ_eq_prod_range (fun j => ((j.factorial : ℕ) : ℤ)) (d₀ + 1),
    Fin.prod_univ_eq_prod_range (fun j => ((j.factorial : ℕ) : ℤ)) (d₁ + 1)]

/-- `Δ = sf d₀ * sf d₁ * det [ C(v i, α) | a i * C(v i, β) ]`. -/
theorem det_ratMat_eq :
    (ratMat d₀ d₁ v a).det = ((sf d₀ * sf d₁ : ℕ) : ℤ) * (chooseMat d₀ d₁ v a).det := by
  have h := congrArg Matrix.det (ratMat_mul d₀ d₁ v a)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, det_descCoeffMat,
    det_descCoeffMat,
    Matrix.det_diagonal, prod_factDiag] at h
  rw [mul_comm ((sf d₀ * sf d₁ : ℕ) : ℤ)]
  simpa using h

/-- **Arithmetic lower bound, divisibility form.** -/
theorem sf_mul_sf_dvd_det_ratMat : ((sf d₀ * sf d₁ : ℕ) : ℤ) ∣ (ratMat d₀ d₁ v a).det :=
  ⟨_, det_ratMat_eq d₀ d₁ v a⟩

/-- **Arithmetic lower bound.** A non-zero rational interpolation determinant has absolute
value at least `∏_{α ≤ d₀} α! * ∏_{β ≤ d₁} β!`. -/
theorem sf_mul_sf_le_abs_det_ratMat (h : (ratMat d₀ d₁ v a).det ≠ 0) :
    ((sf d₀ * sf d₁ : ℕ) : ℤ) ≤ |(ratMat d₀ d₁ v a).det| :=
  Int.le_of_dvd (abs_pos.2 h) ((dvd_abs _ _).2 (sf_mul_sf_dvd_det_ratMat d₀ d₁ v a))

/-- `Δ` with rows and columns `Fin (r₀ + r₁)`: `[v i ^ α | a i * v i ^ γ]`. -/
def rmat (r0 r1 : ℕ) (v a : Fin (r0 + r1) → ℤ) : Matrix (Fin (r0 + r1)) (Fin (r0 + r1)) ℤ :=
  of fun i j => if (j : ℕ) < r0 then v i ^ (j : ℕ) else a i * v i ^ ((j : ℕ) - r0)

/-- `rmat` and `ratMat` have the same determinant (reindexing `Fin (r₀ + r₁) ≃ Fin r₀ ⊕ Fin r₁`). -/
theorem det_rmat_eq (d0 d1 : ℕ) (v a : Fin (d0 + 1 + (d1 + 1)) → ℤ) :
    (rmat (d0 + 1) (d1 + 1) v a).det =
      (ratMat d0 d1 (v ∘ finSumFinEquiv) (a ∘ finSumFinEquiv)).det := by
  rw [← det_submatrix_equiv_self finSumFinEquiv (rmat (d0 + 1) (d1 + 1) v a)]
  congr 1
  ext i j
  rcases j with α | β
  · have := α.isLt
    simp only [rmat, ratMat, submatrix_apply, of_apply, finSumFinEquiv_apply_left,
      Fin.val_castAdd, Sum.elim_inl, Function.comp]
    simp only [this, ↓reduceIte]
  · simp only [rmat, ratMat, submatrix_apply, of_apply, finSumFinEquiv_apply_right,
      Fin.val_natAdd, Sum.elim_inr, Function.comp]
    have h : ¬ d0 + 1 + (β : ℕ) < d0 + 1 := by omega
    simp only [h, ↓reduceIte, Nat.add_sub_cancel_left]

/-- **Lemma 3.2** (integrality) for `rmat`: `G ≤ |Δ|` if `Δ ≠ 0`. -/
theorem G_le_abs_det_rmat {r0 r1 : ℕ} (hr0 : 1 ≤ r0) (hr1 : 1 ≤ r1) (v a : Fin (r0 + r1) → ℤ)
    (h : (rmat r0 r1 v a).det ≠ 0) :
    ((sf (r0 - 1) * sf (r1 - 1) : ℕ) : ℤ) ≤ |(rmat r0 r1 v a).det| := by
  obtain ⟨d0, rfl⟩ : ∃ d0, r0 = d0 + 1 := ⟨r0 - 1, by omega⟩
  obtain ⟨d1, rfl⟩ : ∃ d1, r1 = d1 + 1 := ⟨r1 - 1, by omega⟩
  rw [det_rmat_eq] at h ⊢
  simpa using sf_mul_sf_le_abs_det_ratMat d0 d1 _ _ h

end LargePrimeGaps
