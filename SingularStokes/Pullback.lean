/-
Copyright (c) 2026 Daria. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daria
-/
module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Pullback

Differential `k`-forms on `ℝ^m`, basis alternating forms, pullback along maps `f : ℝ^d → ℝ^m`,
smoothness on open sets, and local naturality `d(f*ω) = f*(dω)`.
-/

@[expose] public section

noncomputable section

open Set Finset

namespace SingularStokes

/-- Definition 3.1: differential `k`-form `ω : ℝ^m → Λ^k(ℝ^m)`.

Определение 3.1: дифференциальная `k`-форма на `ℝ^m`. -/
abbrev DiffForm (k m : ℕ) :=
  (Fin m → ℝ) → (Fin m → ℝ) [⋀^Fin k]→L[ℝ] ℝ

/-- Definition 3.1: pullback `f*ω` of a differential `k`-form along `f : ℝ^d → ℝ^m`.

Определение 3.1: обратный образ `f*ω` дифференциальной `k`-формы вдоль `f : ℝ^d → ℝ^m`. -/
def pullbackForm {d m k : ℕ} (f : (Fin d → ℝ) → (Fin m → ℝ)) (ω : DiffForm k m) :
    DiffForm k d :=
  fun x => (ω (f x)).compContinuousLinearMap (fderiv ℝ f x)

private lemma sum_alt_apply {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {κ : Type*} (s : Finset κ)
    (g : κ → (E [⋀^ι]→L[ℝ] F)) (v : ι → E) :
    (∑ a ∈ s, g a) v = ∑ a ∈ s, g a v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma contDiffOn_finset_prod {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Finset ι} {U : Set E} {g : ι → E → ℝ}
    (hg : ∀ i ∈ s, ContDiffOn ℝ ⊤ (g i) U) :
    ContDiffOn ℝ ⊤ (fun x => ∏ i ∈ s, g i x) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiffOn_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

/-- Definition 3.2: basis alternating `k`-form `dx_{q_0} ∧ ... ∧ dx_{q_{k-1}}` on `ℝ^d`.

Определение 3.2: базисная кососимметрическая `k`-форма `dx_{q_0} ∧ ... ∧ dx_{q_{k-1}}` на
`ℝ^d`. -/
def basisAlt {d k : ℕ} (q : Fin k → Fin d) : (Fin d → ℝ) [⋀^Fin k]→L[ℝ] ℝ :=
  let π : (Fin d → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun v r => v (q r)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  ((Matrix.detRowAlternating (R := ℝ) (n := Fin k)).compLinearMap π).mkContinuous
    (k.factorial : ℝ) fun v => by
      change ‖Matrix.det (Matrix.of fun i j => v i (q j))‖ ≤
        (k.factorial : ℝ) * ∏ i : Fin k, ‖v i‖
      rw [Matrix.det_apply]
      simp only [Matrix.of_apply]
      calc ‖∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ • ∏ i : Fin k, v (σ i) (q i)‖
        _ ≤ ∑ σ : Equiv.Perm (Fin k),
              ‖Equiv.Perm.sign σ • ∏ i : Fin k, v (σ i) (q i)‖ := norm_sum_le _ _
        _ ≤ ∑ _σ : Equiv.Perm (Fin k), ∏ i : Fin k, ‖v i‖ := by
            refine Finset.sum_le_sum fun σ _ => ?_
            have hsign : ‖Equiv.Perm.sign σ • ∏ i : Fin k, v (σ i) (q i)‖ =
                ‖∏ i : Fin k, v (σ i) (q i)‖ := by
              rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
                simp [h, Units.smul_def]
            rw [hsign, norm_prod]
            calc ∏ i : Fin k, ‖v (σ i) (q i)‖
              _ ≤ ∏ i : Fin k, ‖v (σ i)‖ := by
                  gcongr with i _
                  exact norm_le_pi_norm (v (σ i)) (q i)
              _ = ∏ i : Fin k, ‖v i‖ := Fintype.prod_equiv σ _ _ fun _ => rfl
        _ = (k.factorial : ℝ) * ∏ i : Fin k, ‖v i‖ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
              nsmul_eq_mul]

/-- Definition 3.2: evaluation of `basisAlt q` as the determinant of the coordinate matrix.

Определение 3.2: значение базисной формы `basisAlt q` как определитель матрицы координат. -/
theorem basisAlt_apply {d k : ℕ} (q : Fin k → Fin d) (v : Fin k → (Fin d → ℝ)) :
    basisAlt q v = Matrix.det (Matrix.of fun i j => v i (q j)) := rfl

/-- Lemma 3.1 (part 1): value expansion of an alternating `k`-form in the standard basis of `ℝ^d`.

Лемма 3.1 (часть 1): разложение значения `k`-формы по стандартному базису пространства `ℝ^d`. -/
theorem alternating_basis_expand {d k : ℕ} (β : (Fin d → ℝ) [⋀^Fin k]→L[ℝ] ℝ)
    (v : Fin k → (Fin d → ℝ)) :
    β v = ∑ q : Fin k → Fin d, (∏ r : Fin k, v r (q r)) * β (fun r => Pi.single (q r) 1) := by
  have hv : v = fun r => ∑ j : Fin d, v r j • Pi.single j (1 : ℝ) := by
    funext r
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  change β.toAlternatingMap.toMultilinearMap
    (fun r => ∑ j ∈ Finset.univ, v r j • Pi.single j (1 : ℝ)) = _
  rw [MultilinearMap.map_sum_finset]
  have hpi : Fintype.piFinset (fun _ : Fin k => (Finset.univ : Finset (Fin d))) = Finset.univ := by
    ext q
    simp
  rw [hpi]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [MultilinearMap.map_smul_univ]
  rfl

/-- Lemma 3.1 (part 2): representation `β = (k!)⁻¹ ∑_q β(e_{q_0}, ..., e_{q_{k-1}}) · basisAlt q`.

Лемма 3.1 (часть 2): разложение `k`-формы по базисным формам `basisAlt q`. -/
lemma alternating_eq_sum_basisAlt {d k : ℕ} (β : (Fin d → ℝ) [⋀^Fin k]→L[ℝ] ℝ) :
    β = ((k.factorial : ℝ)⁻¹) •
      ∑ q : Fin k → Fin d, β (fun r => Pi.single (q r) 1) • basisAlt (d := d) q := by
  ext v
  rw [ContinuousAlternatingMap.smul_apply, sum_alt_apply]
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  have hsum :
      ∑ q : Fin k → Fin d, β (fun r => Pi.single (q r) 1) * basisAlt (d := d) q v =
        (k.factorial : ℝ) * β v := by
    simp_rw [basisAlt_apply, Matrix.det_apply, Matrix.of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm (σ : Equiv.Perm (Fin k)) :
        ∑ q : Fin k → Fin d,
          β (fun r => Pi.single (q r) 1) *
            (Equiv.Perm.sign σ • ∏ i : Fin k, v (σ i) (q i)) = β v := by
      rw [alternating_basis_expand β v]
      let e : (Fin k → Fin d) ≃ (Fin k → Fin d) := Equiv.arrowCongr σ (Equiv.refl (Fin d))
      refine Fintype.sum_equiv e _ _ fun q => ?_
      have hprod : ∏ i : Fin k, v (σ i) (q i) = ∏ r : Fin k, v r (e q r) :=
        Fintype.prod_equiv σ _ _ fun i => by simp [e]
      have hperm : β (fun r => Pi.single (q r) 1) =
          Equiv.Perm.sign σ • β (fun r => Pi.single (e q r) 1) := by
        have h1 := β.toAlternatingMap.map_perm (fun r => Pi.single (e q r) 1) σ
        simpa [e, Function.comp_def] using h1
      rw [hprod, hperm]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
        simp [h, Units.smul_def, mul_comm]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_mul]

/-- Definition 3.2: continuous linear functional evaluating a `k`-form on a fixed vector tuple.

Определение 3.2: непрерывный линейный функционал вычисления `k`-формы на кортеже векторов. -/
def evalAltCLM {m k : ℕ} (u : Fin k → (Fin m → ℝ)) :
    ((Fin m → ℝ) [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun α => α u
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (∏ r : Fin k, ‖u r‖)
    fun α => by
      rw [mul_comm]
      exact α.le_opNorm u

/-- Definition 3.2: simp evaluation lemma for `evalAltCLM`.

Определение 3.2: формула вычисления функционала `evalAltCLM`. -/
@[simp]
theorem evalAltCLM_apply {m k : ℕ} (u : Fin k → (Fin m → ℝ))
    (α : (Fin m → ℝ) [⋀^Fin k]→L[ℝ] ℝ) :
    evalAltCLM u α = α u := rfl

/-- Lemma 3.2 (part 1): smoothness of the pullback `f*ω` on an open set `U`.

Лемма 3.2 (часть 1): гладкость обратного образа `f*ω` на открытом множестве `U`. -/
theorem pullbackForm_contDiffOn {d m k : ℕ} {U : Set (Fin d → ℝ)} {A : Set (Fin m → ℝ)}
    (hU : IsOpen U)
    {f : (Fin d → ℝ) → (Fin m → ℝ)} (hf : ContDiffOn ℝ ⊤ f U) (hmap : MapsTo f U A)
    {ω : DiffForm k m} (hω : ContDiffOn ℝ ⊤ ω A) :
    ContDiffOn ℝ ⊤ (pullbackForm f ω) U := by
  have hf' : ContDiffOn ℝ ⊤ (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by simp)
  have hωf : ContDiffOn ℝ ⊤ (fun x => ω (f x)) U := hω.comp hf hmap
  have hcoord (j : Fin d) (l : Fin m) :
      ContDiffOn ℝ ⊤ (fun x => fderiv ℝ f x (Pi.single j 1) l) U :=
    (contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin m => ℝ) (i := l)).comp_contDiffOn
      (hf'.clm_apply contDiffOn_const)
  have heval (p : Fin k → Fin m) :
      ContDiffOn ℝ ⊤ (fun x => ω (f x) (fun r => Pi.single (p r) 1)) U :=
    (evalAltCLM (fun r => Pi.single (p r) 1)).contDiff.comp_contDiffOn hωf
  have hcoeff (q : Fin k → Fin d) :
      ContDiffOn ℝ ⊤ (fun x => pullbackForm f ω x (fun r => Pi.single (q r) 1)) U := by
    have heq : (fun x => pullbackForm f ω x (fun r => Pi.single (q r) 1)) =
        fun x => ∑ p : Fin k → Fin m,
          (∏ r : Fin k, fderiv ℝ f x (Pi.single (q r) 1) (p r)) *
            ω (f x) (fun r => Pi.single (p r) 1) := by
      funext x
      exact alternating_basis_expand (ω (f x)) (fun r => fderiv ℝ f x (Pi.single (q r) 1))
    rw [heq]
    refine ContDiffOn.sum fun p _ => ContDiffOn.mul ?_ (heval p)
    exact contDiffOn_finset_prod fun r _ => hcoord (q r) (p r)
  have hform : pullbackForm f ω = fun x =>
      ((k.factorial : ℝ)⁻¹) •
        ∑ q : Fin k → Fin d,
          pullbackForm f ω x (fun r => Pi.single (q r) 1) • basisAlt (d := d) q := by
    funext x
    exact alternating_eq_sum_basisAlt (pullbackForm f ω x)
  rw [hform]
  have hsum : ContDiffOn ℝ ⊤
      (fun x => ∑ q : Fin k → Fin d,
        pullbackForm f ω x (fun r => Pi.single (q r) 1) • basisAlt (d := d) q) U :=
    ContDiffOn.sum fun q _ =>
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (basisAlt (d := d) q)).contDiff.comp_contDiffOn
        (hcoeff q)
  exact (((k.factorial : ℝ)⁻¹ : ℝ) •
    ContinuousLinearMap.id ℝ ((Fin d → ℝ) [⋀^Fin k]→L[ℝ] ℝ)).contDiff.comp_contDiffOn hsum

/-- Lemma 3.2 (part 2): local naturality of the exterior derivative `d(f*ω) = f*(dω)` on `U`.

Лемма 3.2 (часть 2): локальная естественность внешнего дифференциала `d(f*ω) = f*(dω)`. -/
theorem extDeriv_pullbackForm {d m k : ℕ} {U : Set (Fin d → ℝ)} {A : Set (Fin m → ℝ)}
    (hU : IsOpen U) (hA : IsOpen A)
    {f : (Fin d → ℝ) → (Fin m → ℝ)} (hf : ContDiffOn ℝ ⊤ f U) (hmap : MapsTo f U A)
    {ω : DiffForm k m} (hω : ContDiffOn ℝ ⊤ ω A) {x : Fin d → ℝ} (hx : x ∈ U) :
    extDeriv (pullbackForm f ω) x = pullbackForm f (extDeriv ω) x := by
  have hω_diff : DifferentiableAt ℝ ω (f x) :=
    (hω.contDiffAt (hA.mem_nhds (hmap hx))).differentiableAt (by simp)
  have hf_smooth : ContDiffAt ℝ ⊤ f x := hf.contDiffAt (hU.mem_nhds hx)
  exact extDeriv_pullback hω_diff hf_smooth (by simp)

end SingularStokes

end
