/-
Copyright (c) 2026 Daria. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daria
-/
module

public import SingularStokes.StandardCube
public import SingularStokes.Pullback
public import SingularStokes.SingularCube
public import SingularStokes.Chain
import SingularStokes.BoxStokes

/-!
# Stokes

Stokes' theorem for smooth singular cubes and chains on open subsets `A ⊆ ℝ^m`.
-/

@[expose] public section

noncomputable section

open Set Finset MeasureTheory

namespace SingularStokes

/-- Theorem 5.2: Stokes' theorem `∫_σ dω = ∫_{∂σ} ω` for a smooth singular cube in open `A ⊆ ℝ^m`.

Теорема 5.2: теорема Стокса для одного сингулярного куба в открытом множестве `A`. -/
theorem stokes_cube {k m : ℕ} {A : Set (Fin m → ℝ)} (hA : IsOpen A)
    (σ : SmoothSingularCube (k + 1) m A)
    {ω : DiffForm k m} (hω : ContDiffOn ℝ ⊤ ω A) :
    integrateCube σ (extDeriv ω) = integrateChain (boundaryCube σ) ω := by
  rcases σ.exists_open_nbhd with ⟨U, hU, hsub, hsmooth, hmap⟩
  have hη : ContDiffOn ℝ ⊤ (pullbackForm σ.toFun ω) U :=
    pullbackForm_contDiffOn hU hsmooth hmap hω
  have h_eq : ∀ x ∈ unitCube (k + 1),
      pullbackForm σ.toFun (extDeriv ω) x (fun j => Pi.single j 1) =
        extDeriv (pullbackForm σ.toFun ω) x (fun j => Pi.single j 1) := by
    intro x hx
    rw [extDeriv_pullbackForm hU hA hsmooth hmap hω (hsub hx)]
  unfold integrateCube
  have hcongr :
      (∫ x in unitCube (k + 1),
        pullbackForm σ.toFun (extDeriv ω) x (fun j => Pi.single j 1)) =
      ∫ x in unitCube (k + 1),
        extDeriv (pullbackForm σ.toFun ω) x (fun j => Pi.single j 1) :=
    setIntegral_congr_fun measurableSet_Icc h_eq
  rw [hcongr, stokes_std_cube hU hsub hη, integrateChain_boundaryCube]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  have hint (b : Bool) : IntegrableOn
      (fun t => pullbackForm σ.toFun ω (faceInclusion i b t)
        (fun j => Pi.single (i.succAbove j) 1)) (unitCube k) := by
    refine ContinuousOn.integrableOn_compact isCompact_Icc ?_
    have hcont : ContinuousOn
        (fun x => pullbackForm σ.toFun ω x (fun j => Pi.single (i.succAbove j) 1)) U :=
      (evalAltCLM (fun j => Pi.single (i.succAbove j) 1)).continuous.comp_continuousOn
        hη.continuousOn
    exact hcont.comp (faceInclusion_contDiff i b).continuous.continuousOn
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

/-- Theorem 5.2 (expanded form): Stokes' theorem for a cube as an explicit face sum (without
`Finsupp`).

Теорема 5.2 (развернутая форма): теорема Стокса для куба в виде явной суммы по граням. -/
theorem stokes_cube_sum {k m : ℕ} {A : Set (Fin m → ℝ)} (hA : IsOpen A)
    (σ : SmoothSingularCube (k + 1) m A)
    {ω : DiffForm k m} (hω : ContDiffOn ℝ ⊤ ω A) :
    integrateCube σ (extDeriv ω) =
      ∑ i : Fin (k + 1), (-1 : ℝ) ^ (i : ℕ) *
        (integrateCube (singularFace σ i true) ω -
          integrateCube (singularFace σ i false) ω) := by
  rw [stokes_cube hA σ hω, integrateChain_boundaryCube]

/-- Theorem 5.3: Stokes' theorem `∫_c dω = ∫_{∂c} ω` for smooth singular chains in open `A ⊆ ℝ^m`.

Теорема 5.3: теорема Стокса для дифференцируемых сингулярных цепей на открытом `A`. -/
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
    rw [integrateChain_single, boundary_single, integrateChain_zsmul, stokes_cube hA σ hω]

end SingularStokes

end
