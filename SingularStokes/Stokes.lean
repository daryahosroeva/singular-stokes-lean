/-
Copyright (c) 2026 Daria. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daria
-/
import SingularStokes.BoxStokes
import SingularStokes.Chain

/-!
# Stokes

Stokes' theorem for smooth singular cubes and chains on open subsets `A ⊆ ℝ^m`.
-/

noncomputable section

open Set Finset MeasureTheory

namespace SingularStokes

private lemma integrateChain_zero {k m : ℕ} {A : Set (Fin m → ℝ)} (ω : DiffForm k m) :
    integrateChain (0 : SingularChain k m A) ω = 0 := by
  simp [integrateChain]

private lemma integrateChain_add {k m : ℕ} {A : Set (Fin m → ℝ)}
    (c₁ c₂ : SingularChain k m A) (ω : DiffForm k m) :
    integrateChain (c₁ + c₂) ω = integrateChain c₁ ω + integrateChain c₂ ω := by
  unfold integrateChain
  rw [Finsupp.sum_add_index']
  · intro _; simp
  · intro _ a b; push_cast; ring

private def integrateChainHom {k m : ℕ} {A : Set (Fin m → ℝ)} (ω : DiffForm k m) :
    SingularChain k m A →+ ℝ where
  toFun c := integrateChain c ω
  map_zero' := integrateChain_zero ω
  map_add' c₁ c₂ := integrateChain_add c₁ c₂ ω

private lemma integrateChain_single {k m : ℕ} {A : Set (Fin m → ℝ)}
    (σ : SmoothSingularCube k m A) (a : ℤ) (ω : DiffForm k m) :
    integrateChain (Finsupp.single σ a) ω = (a : ℝ) * integrateCube σ ω := by
  simp [integrateChain, Finsupp.sum_single_index]

/-- Теорема 4.2: теорема Стокса для одного сингулярного куба в открытом множестве A. -/
theorem stokes_cube {k m : ℕ} {A : Set (Fin m → ℝ)} (hA : IsOpen A)
    (σ : SmoothSingularCube (k + 1) m A)
    {ω : DiffForm k m} (hω : ContDiffOn ℝ ⊤ ω A) :
    integrateCube σ (extDeriv ω) = integrateChain (boundaryCube σ) ω := by
  rcases σ.exists_open_nbhd with ⟨U, hU, hsub, hsmooth, hmap⟩
  have hη : ContDiffOn ℝ ⊤ (pullbackForm σ.toFun ω) U :=
    pullbackForm_contDiffOn hU hA hsmooth hmap hω
  have h_eq : ∀ x ∈ unitCube (k + 1),
      pullbackForm σ.toFun (extDeriv ω) x (fun j => Pi.single j 1) =
        extDeriv (pullbackForm σ.toFun ω) x (fun j => Pi.single j 1) := by
    intro x hx
    rw [extDeriv_pullbackForm hU hA hsmooth hmap hω (hsub hx)]
  have hrhs : integrateChain (boundaryCube σ) ω =
      ∑ i : Fin (k + 1), (-1 : ℝ) ^ (i : ℕ) *
        (integrateCube (singularFace σ i true) ω - integrateCube (singularFace σ i false) ω) := by
    change integrateChainHom ω (boundaryCube σ) = _
    unfold boundaryCube
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, map_sub]
    change ((-1 : ℤ) ^ (i : ℕ)) •
      (integrateChain (Finsupp.single (singularFace σ i true) 1) ω -
        integrateChain (Finsupp.single (singularFace σ i false) 1) ω) = _
    rw [integrateChain_single, integrateChain_single, zsmul_eq_mul]
    simp
  unfold integrateCube
  have hcongr :
      (∫ x in unitCube (k + 1),
        pullbackForm σ.toFun (extDeriv ω) x (fun j => Pi.single j 1)) =
      ∫ x in unitCube (k + 1),
        extDeriv (pullbackForm σ.toFun ω) x (fun j => Pi.single j 1) :=
    setIntegral_congr_fun measurableSet_Icc h_eq
  rw [hcongr, stokes_std_cube hU hsub hη, hrhs]
  simp only [unitCube]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  have hev_cont : Continuous fun α : (Fin (k + 1) → ℝ) [⋀^Fin k]→L[ℝ] ℝ =>
      α (fun j => Pi.single (i.succAbove j) 1) := by
    let L : ((Fin (k + 1) → ℝ) [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ :=
      LinearMap.mkContinuous
        { toFun := fun α => α (fun j => Pi.single (i.succAbove j) 1)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
        (∏ j : Fin k, ‖(Pi.single (i.succAbove j) (1 : ℝ) : Fin (k + 1) → ℝ)‖)
        fun α => by
          rw [mul_comm]
          exact α.le_opNorm _
    exact L.continuous
  have hint (b : Bool) : IntegrableOn
      (fun t => pullbackForm σ.toFun ω (faceInclusion i b t)
        (fun j => Pi.single (i.succAbove j) 1)) (unitCube k) := by
    refine ContinuousOn.integrableOn_compact isCompact_Icc ?_
    exact (hev_cont.comp_continuousOn hη.continuousOn).comp
      (faceInclusion_contDiff i b).continuous.continuousOn
      fun t ht => hsub (faceInclusion_mapsTo_unitCube i b ht)
  change (∫ t in unitCube k,
      (pullbackForm σ.toFun ω (faceInclusion i true t)
          (fun j => Pi.single (i.succAbove j) 1) -
        pullbackForm σ.toFun ω (faceInclusion i false t)
          (fun j => Pi.single (i.succAbove j) 1))) = _
  rw [integral_sub (hint true) (hint false)]
  unfold integrateCube
  congr 1
  · exact setIntegral_congr_fun measurableSet_Icc fun t ht => face_matching σ ω i true ht
  · exact setIntegral_congr_fun measurableSet_Icc fun t ht => face_matching σ ω i false ht

/-- Теорема 4.3: теорема Стокса для дифференцируемых сингулярных цепей на открытом множестве A. -/
theorem stokes_chains {k m : ℕ} {A : Set (Fin m → ℝ)} (hA : IsOpen A)
    (c : SingularChain (k + 1) m A)
    {ω : DiffForm k m} (hω : ContDiffOn ℝ ⊤ ω A) :
    integrateChain c (extDeriv ω) = integrateChain (boundary c) ω := by
  induction c using Finsupp.induction_linear with
  | zero =>
    rw [map_zero, integrateChain_zero, integrateChain_zero]
  | add c₁ c₂ h₁ h₂ =>
    rw [integrateChain_add, map_add, integrateChain_add, h₁, h₂]
  | single σ a =>
    rw [integrateChain_single, boundary_single]
    have hz : integrateChain (a • boundaryCube σ) ω =
        (a : ℝ) * integrateChain (boundaryCube σ) ω := by
      simpa [integrateChainHom, zsmul_eq_mul] using
        (integrateChainHom ω).map_zsmul a (boundaryCube σ)
    rw [hz, stokes_cube hA σ hω]

end SingularStokes

end