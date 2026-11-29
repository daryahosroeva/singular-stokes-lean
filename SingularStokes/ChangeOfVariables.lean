/-
Copyright (c) 2026 Daria. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daria
-/
module

public import SingularStokes.StandardCube
public import SingularStokes.Pullback
public import SingularStokes.SingularCube
public import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# ChangeOfVariables

Change-of-variables bridge from measurable domains in `ℝ^n` to smooth singular `n`-cubes
(with arbitrary orientation sign `s ∈ {1, -1}` and non-strict Jacobian sign condition),
and orientation reversal of singular cubes (`integrateCube_reverse`).
-/

@[expose] public section

noncomputable section

open Set Finset MeasureTheory

namespace SingularStokes

/-- Lemma 6.1: top-degree alternating form transforms by `det L`, `α(L e_0, ..., L e_{n-1}) = det
L · α(e)`.

Лемма 6.1: действие линейного оператора на форму старшей степени через определитель `det L`. -/
lemma alternating_comp_linearMap_det {n : ℕ}
    (α : (Fin n → ℝ) [⋀^Fin n]→L[ℝ] ℝ) (L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :
    α (fun j => L (Pi.single j 1)) =
      LinearMap.det (L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) * α (fun j => Pi.single j 1) := by
  rw [alternating_basis_expand α (fun j => L (Pi.single j 1))]
  classical
  let S : Finset (Fin n → Fin n) :=
    Finset.univ.image fun σ : Equiv.Perm (Fin n) => (σ : Fin n → Fin n)
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · rw [Finset.sum_image fun σ₁ _ σ₂ _ h => Equiv.coe_fn_injective h]
    have hterm (σ : Equiv.Perm (Fin n)) :
        (∏ j : Fin n, L (Pi.single j 1) (σ j)) * α (fun j => Pi.single (σ j) 1) =
          (Equiv.Perm.sign σ • ∏ j : Fin n, L (Pi.single j 1) (σ j)) *
            α (fun j => Pi.single j 1) := by
      have hperm : α (fun j => Pi.single (σ j) 1) =
          Equiv.Perm.sign σ • α (fun j => Pi.single j 1) :=
        α.toAlternatingMap.map_perm (fun j => Pi.single j 1) σ
      rw [hperm]
      simp only [Units.smul_def, zsmul_eq_mul]
      ring
    simp_rw [hterm, ← Finset.sum_mul]
    congr 1
    let b := Pi.basisFun ℝ (Fin n)
    rw [← LinearMap.det_toMatrix b (L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)), Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [b, ContinuousLinearMap.coe_coe, Units.smul_def]
  · intro q _ hq
    have hnotinj : ¬ Function.Injective q := by
      intro hinj
      apply hq
      exact Finset.mem_image.mpr
        ⟨Equiv.ofBijective q (Finite.injective_iff_bijective.mp hinj), Finset.mem_univ _, rfl⟩
    simp only [Function.Injective, not_forall] at hnotinj
    rcases hnotinj with ⟨a, b, hab, hne⟩
    have hzero : α (fun j => Pi.single (q j) 1) = 0 :=
      α.toAlternatingMap.map_eq_zero_of_eq (fun j => Pi.single (q j) 1) (by rw [hab]) hne
    simp [hzero]

/-- Proposition 6.1: change-of-variables bridge from a domain integral `∫_D ω` to `s · ∫_σ ω` (`s
∈ {1, -1}`).

Предложение 6.1: переход от интеграла по области `D ⊆ ℝ^n` к интегралу по сингулярному кубу
`σ`. -/
theorem integral_domain_eq_integrateCube {n : ℕ} {A D : Set (Fin n → ℝ)}
    (s : ℝ) (hs : s = 1 ∨ s = -1)
    (hbdry : volume (D \ interior D) = 0)
    (σ : SmoothSingularCube n n A)
    (hbij : BijOn σ.toFun (openUnitCube n) (interior D))
    (hdet : ∀ x ∈ openUnitCube n,
      0 ≤ s * LinearMap.det (fderiv ℝ σ.toFun x : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)))
    (ω : DiffForm n n) :
    ∫ y in D, ω y (fun j => Pi.single j 1) = s * integrateCube σ ω := by
  rcases σ.exists_open_nbhd with ⟨U, hU, hsub, hsmooth, _⟩
  have hD_ae : D =ᵐ[volume] interior D := by
    rw [MeasureTheory.ae_eq_set]
    exact ⟨hbdry, by simp [Set.sdiff_eq_empty.mpr interior_subset]⟩
  rw [setIntegral_congr_set hD_ae, ← hbij.image_eq]
  have hopen_meas : MeasurableSet (openUnitCube n) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hf' : ∀ x ∈ openUnitCube n,
      HasFDerivWithinAt σ.toFun (fderiv ℝ σ.toFun x) (openUnitCube n) x := fun x hx =>
    ((hsmooth.contDiffAt (hU.mem_nhds (hsub (openUnitCube_subset_unitCube n hx)))).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt
  rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
    hopen_meas hf' hbij.injOn]
  unfold integrateCube
  rw [← setIntegral_congr_set (openUnitCube_ae_eq_unitCube n), ← integral_const_mul]
  refine setIntegral_congr_fun hopen_meas fun x hx => ?_
  change |LinearMap.det (fderiv ℝ σ.toFun x : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))| *
      ω (σ.toFun x) (fun j => Pi.single j 1) =
    s * ω (σ.toFun x) (fun j => fderiv ℝ σ.toFun x (Pi.single j 1))
  rw [alternating_comp_linearMap_det]
  have habs :
      |LinearMap.det (fderiv ℝ σ.toFun x : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))| =
        s * LinearMap.det (fderiv ℝ σ.toFun x : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) := by
    have h := hdet x hx
    rcases hs with rfl | rfl
    · rw [one_mul] at h ⊢
      exact abs_of_nonneg h
    · rw [abs_of_nonpos (by linarith)]
      ring
  rw [habs, mul_assoc]

/-- Proposition 6.2: coordinate reflection `t_i ↦ 1 - t_i` on the unit cube.

Предложение 6.2: отражение `i`-й координаты на единичном кубе: `t_i ↦ 1 - t_i`. -/
def reverseCoord {k : ℕ} (i : Fin k) (t : Fin k → ℝ) : Fin k → ℝ :=
  fun j => if j = i then 1 - t i else t j

/-- Proposition 6.2: smoothness (`C^∞`) of the coordinate reflection `reverseCoord i`.

Предложение 6.2: бесконечная дифференцируемость отражения координаты `reverseCoord i`. -/
theorem reverseCoord_contDiff {k : ℕ} (i : Fin k) :
    ContDiff ℝ ⊤ (reverseCoord i) := by
  refine contDiff_pi.mpr fun j => ?_
  by_cases h : j = i
  · subst h
    have heq : (fun t : Fin k → ℝ => reverseCoord j t j) = fun t => 1 - t j := by
      funext t; simp [reverseCoord]
    rw [heq]
    exact contDiff_const.sub
      (contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin k => ℝ) (i := j))
  · have heq : (fun t : Fin k → ℝ => reverseCoord i t j) = fun t => t j := by
      funext t; simp [reverseCoord, h]
    rw [heq]
    exact contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin k => ℝ) (i := j)

/-- Proposition 6.2: `reverseCoord i` maps the unit cube `I^k` into itself.

Предложение 6.2: отражение `reverseCoord i` переводит единичный куб `I^k` в себя. -/
theorem reverseCoord_mapsTo_unitCube {k : ℕ} (i : Fin k) :
    MapsTo (reverseCoord i) (unitCube k) (unitCube k) := by
  intro t ht
  constructor
  · intro j
    simp only [reverseCoord]
    split_ifs
    · exact sub_nonneg.mpr (ht.2 i)
    · exact ht.1 j
  · intro j
    simp only [reverseCoord]
    split_ifs
    · exact sub_le_self 1 (ht.1 i)
    · exact ht.2 j

/-- Proposition 6.2: involutivity `reverseCoord i (reverseCoord i t) = t`.

Предложение 6.2: инволютивность отражения `reverseCoord i`. -/
theorem reverseCoord_reverseCoord {k : ℕ} (i : Fin k) (t : Fin k → ℝ) :
    reverseCoord i (reverseCoord i t) = t := by
  ext j
  simp only [reverseCoord]
  split_ifs with h
  · subst h; ring
  · rfl

/-- Proposition 6.2: singular cube with reversed orientation along the `i`-th coordinate.

Предложение 6.2: сингулярный куб с обращенной ориентацией по `i`-й координате. -/
def reverseCube {k m : ℕ} {A : Set (Fin m → ℝ)}
    (σ : SmoothSingularCube k m A) (i : Fin k) : SmoothSingularCube k m A where
  toFun := σ.toFun ∘ reverseCoord i
  exists_open_nbhd := by
    rcases σ.exists_open_nbhd with ⟨U, hU, hsub, hsmooth, hmap⟩
    refine ⟨reverseCoord i ⁻¹' U, ?_, ?_, ?_, ?_⟩
    · exact hU.preimage (reverseCoord_contDiff i).continuous
    · exact fun t ht => hsub (reverseCoord_mapsTo_unitCube i ht)
    · exact hsmooth.comp (reverseCoord_contDiff i).contDiffOn (mapsTo_preimage _ _)
    · intro t ht; exact hmap ht

private def reverseCoordCLM {k : ℕ} (i : Fin k) :
    (Fin k → ℝ) →L[ℝ] (Fin k → ℝ) :=
  ContinuousLinearMap.pi fun j =>
    if j = i then -(ContinuousLinearMap.proj i : (Fin k → ℝ) →L[ℝ] ℝ)
    else (ContinuousLinearMap.proj j : (Fin k → ℝ) →L[ℝ] ℝ)

private lemma hasFDerivAt_reverseCoord {k : ℕ} (i : Fin k) (t : Fin k → ℝ) :
    HasFDerivAt (reverseCoord i) (reverseCoordCLM i) t := by
  have hEq : reverseCoord i = fun x => reverseCoordCLM i x + Pi.single i 1 := by
    funext x
    ext j
    simp only [reverseCoord, reverseCoordCLM, Pi.add_apply, ContinuousLinearMap.pi_apply]
    by_cases h : j = i
    · subst h
      simp only [↓reduceIte, neg_apply, ContinuousLinearMap.proj_apply, Pi.single_eq_same]
      ring
    · simp [h]
  rw [hEq]
  simpa using (reverseCoordCLM i).hasFDerivAt.add (hasFDerivAt_const (Pi.single i (1 : ℝ)) t)

private lemma reverseCoordCLM_single {k : ℕ} (i j : Fin k) :
    reverseCoordCLM i (Pi.single j 1) =
      (if j = i then (-1 : ℝ) else 1) • Pi.single j 1 := by
  ext r
  simp only [reverseCoordCLM, ContinuousLinearMap.pi_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hri : r = i
  · subst hri
    simp only [↓reduceIte, neg_apply, ContinuousLinearMap.proj_apply, Pi.single_apply]
    by_cases hrj : r = j
    · subst hrj; simp
    · simp [hrj, Ne.symm hrj]
  · simp only [hri, ↓reduceIte, ContinuousLinearMap.proj_apply, Pi.single_apply]
    by_cases hrj : r = j
    · subst hrj; simp [hri]
    · simp [hrj]

private lemma det_reverseCoordCLM {k : ℕ} (i : Fin k) :
    LinearMap.det (reverseCoordCLM i : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ)) = -1 := by
  let b := Pi.basisFun ℝ (Fin k)
  rw [← LinearMap.det_toMatrix b]
  have hmat : LinearMap.toMatrix b b
      (reverseCoordCLM i : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ)) =
      Matrix.diagonal (fun j => if j = i then (-1 : ℝ) else 1) := by
    ext r j
    simp only [b, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr,
      ContinuousLinearMap.coe_coe, Matrix.diagonal_apply, reverseCoordCLM_single,
      Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases hrj : r = j
    · subst hrj; simp
    · simp [hrj]
  rw [hmat, Matrix.det_diagonal, Finset.prod_ite_eq']
  simp

/-- Proposition 6.2: reversing one coordinate of a singular cube negates its integral.

Предложение 6.2: отражение одной координаты параметризации меняет знак интеграла по кубу. -/
theorem integrateCube_reverse {k m : ℕ} {A : Set (Fin m → ℝ)}
    (σ : SmoothSingularCube k m A) (i : Fin k) (ω : DiffForm k m) :
    integrateCube (reverseCube σ i) ω = -integrateCube σ ω := by
  have hmeas : MeasurableSet (unitCube k) := measurableSet_Icc
  have hvol : integrateCube σ ω =
      ∫ t in unitCube k,
        pullbackForm σ.toFun ω (reverseCoord i t) (fun j => Pi.single j 1) := by
    have hbij : BijOn (reverseCoord i) (unitCube k) (unitCube k) :=
      ⟨reverseCoord_mapsTo_unitCube i,
        fun x _ y _ h => by
          simpa [reverseCoord_reverseCoord] using congrArg (reverseCoord i) h,
        fun y hy => ⟨reverseCoord i y, reverseCoord_mapsTo_unitCube i hy,
          reverseCoord_reverseCoord i y⟩⟩
    have hf' : ∀ t ∈ unitCube k,
        HasFDerivWithinAt (reverseCoord i) (reverseCoordCLM i) (unitCube k) t :=
      fun t _ => (hasFDerivAt_reverseCoord i t).hasFDerivWithinAt
    unfold integrateCube
    conv_lhs => rw [← hbij.image_eq]
    rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
      hmeas hf' hbij.injOn]
    refine setIntegral_congr_fun hmeas fun t _ => ?_
    change |LinearMap.det (reverseCoordCLM i : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ))| * _ = _
    rw [det_reverseCoordCLM]
    simp
  have hpoint (t : Fin k → ℝ) (ht : t ∈ unitCube k) :
      pullbackForm (reverseCube σ i).toFun ω t (fun j => Pi.single j 1) =
        -(pullbackForm σ.toFun ω (reverseCoord i t) (fun j => Pi.single j 1)) := by
    rcases σ.exists_open_nbhd with ⟨U, hU, hsub, hsmooth, _⟩
    have hmem : reverseCoord i t ∈ U := hsub (reverseCoord_mapsTo_unitCube i ht)
    have hσ : DifferentiableAt ℝ σ.toFun (reverseCoord i t) :=
      (hsmooth.contDiffAt (hU.mem_nhds hmem)).differentiableAt (by simp)
    have hr : DifferentiableAt ℝ (reverseCoord i) t :=
      (hasFDerivAt_reverseCoord i t).differentiableAt
    simp only [pullbackForm, reverseCube,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_apply]
    have harg :
        (⇑(fderiv ℝ (σ.toFun ∘ reverseCoord i) t) ∘ fun j : Fin k => Pi.single j (1 : ℝ)) =
        fun j => (if j = i then (-1 : ℝ) else 1) •
          fderiv ℝ σ.toFun (reverseCoord i t) (Pi.single j 1) := by
      funext j
      simp only [Function.comp_apply]
      rw [fderiv_comp t hσ hr, ContinuousLinearMap.comp_apply,
        (hasFDerivAt_reverseCoord i t).fderiv, reverseCoordCLM_single, map_smul]
    rw [harg]
    change (ω (σ.toFun (reverseCoord i t))).toAlternatingMap.toMultilinearMap
      (fun j => (if j = i then (-1 : ℝ) else 1) •
        fderiv ℝ σ.toFun (reverseCoord i t) (Pi.single j 1)) = _
    rw [MultilinearMap.map_smul_univ]
    simp only [RingHom.id_apply, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte,
      neg_smul, one_smul]
    rfl
  rw [hvol]
  unfold integrateCube
  rw [setIntegral_congr_fun hmeas hpoint, integral_neg]

end SingularStokes

end
