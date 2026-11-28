/-
Copyright (c) 2026 Daria. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daria
-/
import SingularStokes.SingularCube
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.LinearAlgebra.Determinant

/-!
# ChangeOfVariables

Change-of-variables bridge from measurable domains in `ℝ^n` to smooth singular `n`-cubes.
-/

noncomputable section

open Set Finset MeasureTheory

namespace SingularStokes

/-- Открытый единичный n-мерный куб (0, 1)^n. -/
def openUnitCube (n : ℕ) : Set (Fin n → ℝ) :=
  Set.pi univ fun _ => Ioo (0 : ℝ) 1

/-- Действие линейного оператора на n-форму в ℝ^n умножает её на определитель оператора. -/
private lemma alternating_comp_linearMap_det {n : ℕ}
    (α : (Fin n → ℝ) [⋀^Fin n]→L[ℝ] ℝ) (L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :
    α (fun j => L (Pi.single j 1)) =
      LinearMap.det (L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) * α (fun j => Pi.single j 1) := by
  have hv : (fun j : Fin n => L (Pi.single j 1)) =
      fun j => ∑ i : Fin n, L (Pi.single j 1) i • Pi.single i (1 : ℝ) := by
    funext j
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  change α.toAlternatingMap.toMultilinearMap
    (fun j => ∑ i ∈ Finset.univ, L (Pi.single j 1) i • Pi.single i (1 : ℝ)) = _
  rw [MultilinearMap.map_sum_finset]
  have hpi : Fintype.piFinset (fun _ : Fin n => (Finset.univ : Finset (Fin n))) = Finset.univ := by
    ext q
    simp
  rw [hpi]
  have hsimp :
      ∑ q : Fin n → Fin n,
        α.toAlternatingMap.toMultilinearMap (fun j => L (Pi.single j 1) (q j) • Pi.single (q j) 1) =
      ∑ q : Fin n → Fin n,
        (∏ j : Fin n, L (Pi.single j 1) (q j)) * α (fun j => Pi.single (q j) 1) := by
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [MultilinearMap.map_smul_univ]
    rfl
  rw [hsimp]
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
    rw [← LinearMap.det_toMatrix b (L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))]
    rw [Matrix.det_apply]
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

/-- Предложение 5.1: переход от интеграла по измеримой области D ⊆ ℝ^n к интегралу по кубу σ. -/
theorem integral_domain_eq_integrateCube {n : ℕ} {A D : Set (Fin n → ℝ)}
    (_hA : IsOpen A) (_hDA : D ⊆ A) (_hDm : MeasurableSet D)
    (hbdry : volume (D \ interior D) = 0)
    (σ : SmoothSingularCube n n A)
    (hbij : BijOn σ.toFun (openUnitCube n) (interior D))
    (hdet : ∀ x ∈ openUnitCube n,
      0 < LinearMap.det (fderiv ℝ σ.toFun x : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)))
    {ω : DiffForm n n} (_hω : ContinuousOn ω A) :
    ∫ y in D, ω y (fun j => Pi.single j 1) = integrateCube σ ω := by
  rcases σ.exists_open_nbhd with ⟨U, hU, hsub, hsmooth, _⟩
  have h_open_sub : openUnitCube n ⊆ unitCube n := fun x hx =>
    ⟨fun i => le_of_lt (hx i trivial).1, fun i => le_of_lt (hx i trivial).2⟩
  have hD_ae : D =ᵐ[volume] interior D := by
    rw [MeasureTheory.ae_eq_set]
    exact ⟨hbdry, by simp [Set.sdiff_eq_empty.mpr interior_subset]⟩
  have hcube_ae : openUnitCube n =ᵐ[volume] unitCube n := by
    rw [MeasureTheory.ae_eq_set]
    refine ⟨by simp [Set.sdiff_eq_empty.mpr h_open_sub], ?_⟩
    have hcover : unitCube n \ openUnitCube n ⊆
        ⋃ i : Fin n, Set.pi univ fun j => if j = i then ({0, 1} : Set ℝ) else Icc (0 : ℝ) 1 := by
      intro x ⟨hx_icc, hx_not_ioo⟩
      have hex : ∃ i : Fin n, x i ∉ Ioo (0 : ℝ) 1 := by
        by_contra hall
        push Not at hall
        exact hx_not_ioo fun i _ => hall i
      rcases hex with ⟨i, hi⟩
      refine mem_iUnion.mpr ⟨i, fun j _ => ?_⟩
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte, mem_insert_iff, mem_singleton_iff]
        simp only [Set.mem_Ioo, not_and_or, not_lt] at hi
        rcases hi with h | h
        · exact Or.inl (le_antisymm h (hx_icc.1 j))
        · exact Or.inr (le_antisymm (hx_icc.2 j) h)
      · simp only [hji, ↓reduceIte, Set.mem_Icc]
        exact ⟨hx_icc.1 j, hx_icc.2 j⟩
    refine measure_mono_null hcover (measure_iUnion_null fun i => ?_)
    change (Measure.pi fun _ : Fin n => (volume : Measure ℝ)) _ = 0
    rw [Measure.pi_pi]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp only [↓reduceIte]
    exact (Set.toFinite ({0, 1} : Set ℝ)).measure_zero volume
  rw [setIntegral_congr_set hD_ae, ← hbij.image_eq]
  have hopen_meas : MeasurableSet (openUnitCube n) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hf' : ∀ x ∈ openUnitCube n,
      HasFDerivWithinAt σ.toFun (fderiv ℝ σ.toFun x) (openUnitCube n) x := fun x hx =>
    ((hsmooth.contDiffAt (hU.mem_nhds (hsub (h_open_sub hx)))).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt
  rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
    hopen_meas hf' hbij.injOn]
  unfold integrateCube
  rw [← setIntegral_congr_set hcube_ae]
  refine setIntegral_congr_fun hopen_meas fun x hx => ?_
  have hpos : 0 < LinearMap.det (fderiv ℝ σ.toFun x : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) := hdet x hx
  change |LinearMap.det (fderiv ℝ σ.toFun x : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))| *
      ω (σ.toFun x) (fun j => Pi.single j 1) =
    ω (σ.toFun x) (fun j => fderiv ℝ σ.toFun x (Pi.single j 1))
  rw [abs_of_pos hpos, alternating_comp_linearMap_det]

end SingularStokes
end
