/-
Copyright (c) 2026 Daria. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daria
-/
module

public import SingularStokes.Pullback
public import SingularStokes.SingularCube
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
import SingularStokes.StandardCube

/-!
# Chain

Singular chains, boundary operator `∂`, integration over chains (with full linearity API),
and `∂² = 0`.
-/

@[expose] public section

noncomputable section

open Finset

namespace SingularStokes

/-- Definition 5.2: singular `k`-chain in `A ⊆ ℝ^m` as an element of `ℤ[Q_k(A)]`.

Определение 5.2: сингулярная `k`-мерная цепь в `A ⊆ ℝ^m`. -/
abbrev SingularChain (k m : ℕ) (A : Set (Fin m → ℝ)) :=
  SmoothSingularCube k m A →₀ ℤ

/-- Definition 5.2: boundary chain of a single `(k+1)`-cube, `∂σ = ∑ (-1)^i (σ_{(i,1)} -
σ_{(i,0)})`.

Определение 5.2: граница одного сингулярного `(k+1)`-мерного куба. -/
def boundaryCube {k m : ℕ} {A : Set (Fin m → ℝ)}
    (σ : SmoothSingularCube (k + 1) m A) : SingularChain k m A :=
  ∑ i : Fin (k + 1),
    ((-1 : ℤ) ^ (i : ℕ)) •
      (Finsupp.single (singularFace σ i true) 1 - Finsupp.single (singularFace σ i false) 1)

/-- Definition 5.2: boundary operator `∂ : C_{k+1}(A) →+ C_k(A)` extended by `ℤ`-linearity.

Определение 5.2: оператор границы `∂ : C_{k+1}(A) →+ C_k(A)`, продолженный по `ℤ`-линейности. -/
def boundary {k m : ℕ} {A : Set (Fin m → ℝ)} :
    SingularChain (k + 1) m A →+ SingularChain k m A :=
  Finsupp.liftAddHom fun σ =>
    { toFun := fun a : ℤ => a • boundaryCube σ
      map_zero' := zero_zsmul _
      map_add' := fun a b => add_zsmul (boundaryCube σ) a b }

/-- Definition 5.2: integral of a `k`-form `ω` over a singular `k`-chain `c`.

Определение 5.2: интеграл `k`-формы `ω` по сингулярной `k`-мерной цепи `c`. -/
def integrateChain {k m : ℕ} {A : Set (Fin m → ℝ)}
    (c : SingularChain k m A) (ω : DiffForm k m) : ℝ :=
  c.sum fun σ a => (a : ℝ) * integrateCube σ ω

/-- Definition 5.2: integral over the zero chain vanishes.

Определение 5.2: интеграл по нулевой цепи равен нулю. -/
@[simp]
theorem integrateChain_zero {k m : ℕ} {A : Set (Fin m → ℝ)} (ω : DiffForm k m) :
    integrateChain (0 : SingularChain k m A) ω = 0 := by
  simp [integrateChain]

/-- Definition 5.2: additivity of chain integration.

Определение 5.2: аддитивность интеграла по цепям. -/
theorem integrateChain_add {k m : ℕ} {A : Set (Fin m → ℝ)}
    (c₁ c₂ : SingularChain k m A) (ω : DiffForm k m) :
    integrateChain (c₁ + c₂) ω = integrateChain c₁ ω + integrateChain c₂ ω := by
  unfold integrateChain
  rw [Finsupp.sum_add_index']
  · intro _; simp
  · intro _ a b; push_cast; ring

/-- Definition 5.2: chain integration as an additive group homomorphism `C_k(A) →+ ℝ`.

Определение 5.2: интеграл по цепи как гомоморфизм абелевых групп `C_k(A) →+ ℝ`. -/
def integrateChainHom {k m : ℕ} {A : Set (Fin m → ℝ)} (ω : DiffForm k m) :
    SingularChain k m A →+ ℝ where
  toFun c := integrateChain c ω
  map_zero' := integrateChain_zero ω
  map_add' c₁ c₂ := integrateChain_add c₁ c₂ ω

/-- Definition 5.2: integral over a single-cube chain `a · σ`.

Определение 5.2: интеграл по элементарной цепи из одного куба с коэффициентом `a`. -/
@[simp]
theorem integrateChain_single {k m : ℕ} {A : Set (Fin m → ℝ)}
    (σ : SmoothSingularCube k m A) (a : ℤ) (ω : DiffForm k m) :
    integrateChain (Finsupp.single σ a) ω = (a : ℝ) * integrateCube σ ω := by
  simp [integrateChain, Finsupp.sum_single_index]

/-- Definition 5.2: integral over the negated chain `-c`.

Определение 5.2: интеграл по противоположной цепи `-c`. -/
theorem integrateChain_neg {k m : ℕ} {A : Set (Fin m → ℝ)}
    (c : SingularChain k m A) (ω : DiffForm k m) :
    integrateChain (-c) ω = -integrateChain c ω :=
  (integrateChainHom ω).map_neg c

/-- Definition 5.2: integral over a difference of chains `c₁ - c₂`.

Определение 5.2: интеграл по разности цепей `c₁ - c₂`. -/
theorem integrateChain_sub {k m : ℕ} {A : Set (Fin m → ℝ)}
    (c₁ c₂ : SingularChain k m A) (ω : DiffForm k m) :
    integrateChain (c₁ - c₂) ω = integrateChain c₁ ω - integrateChain c₂ ω :=
  (integrateChainHom ω).map_sub c₁ c₂

/-- Definition 5.2: integral over an integer scalar multiple `a • c`.

Определение 5.2: интеграл по целочисленному кратному цепи `a • c`. -/
theorem integrateChain_zsmul {k m : ℕ} {A : Set (Fin m → ℝ)}
    (a : ℤ) (c : SingularChain k m A) (ω : DiffForm k m) :
    integrateChain (a • c) ω = (a : ℝ) * integrateChain c ω := by
  simpa [integrateChainHom, zsmul_eq_mul] using (integrateChainHom ω).map_zsmul a c

/-- Definition 5.2: expansion of `∫_{∂σ} ω` as an alternating sum over the faces of `σ`.

Определение 5.2: разложение интеграла по границе одного куба в сумму по граням. -/
theorem integrateChain_boundaryCube {k m : ℕ} {A : Set (Fin m → ℝ)}
    (σ : SmoothSingularCube (k + 1) m A) (ω : DiffForm k m) :
    integrateChain (boundaryCube σ) ω =
      ∑ i : Fin (k + 1), (-1 : ℝ) ^ (i : ℕ) *
        (integrateCube (singularFace σ i true) ω -
          integrateCube (singularFace σ i false) ω) := by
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

/-- Definition 5.2: boundary of a single-cube chain `a · σ`.

Определение 5.2: граница элементарной цепи из одного куба с коэффициентом `a`. -/
theorem boundary_single {k m : ℕ} {A : Set (Fin m → ℝ)}
    (σ : SmoothSingularCube (k + 1) m A) (a : ℤ) :
    boundary (Finsupp.single σ a) = a • boundaryCube σ := by
  simp [boundary]

/-- Theorem 5.1 (helper): cubical identity for iterated faces of a singular cube when `a ≤ b`.

Теорема 5.1 (вспомогательная): кубическое тождество повторного взятия граней при `a ≤ b`. -/
theorem singularFace_singularFace {k m : ℕ} {A : Set (Fin m → ℝ)}
    (σ : SmoothSingularCube (k + 2) m A) {a b : Fin (k + 1)} (hab : a ≤ b) (ε δ : Bool) :
    singularFace (singularFace σ b.succ δ) a ε =
      singularFace (singularFace σ a.castSucc ε) b δ := by
  apply SmoothSingularCube.ext
  funext s
  simp only [singularFace, Function.comp_apply]
  rw [faceInclusion_comp_faceInclusion hab ε δ s]

/-- Theorem 5.1 (cube case): boundary-of-boundary identity `∂(∂σ) = 0` for a single cube.

Теорема 5.1 (для куба): тождество `∂(∂σ) = 0` для одного сингулярного куба. -/
theorem boundary_boundaryCube {k m : ℕ} {A : Set (Fin m → ℝ)}
    (σ : SmoothSingularCube (k + 2) m A) :
    boundary (boundaryCube σ) = 0 := by
  let term (i : Fin (k + 2)) (j : Fin (k + 1)) : SingularChain k m A :=
    ((-1 : ℤ) ^ ((i : ℕ) + (j : ℕ))) •
      ((Finsupp.single (singularFace (singularFace σ i true) j true) 1 -
        Finsupp.single (singularFace (singularFace σ i true) j false) 1) -
       (Finsupp.single (singularFace (singularFace σ i false) j true) 1 -
        Finsupp.single (singularFace (singularFace σ i false) j false) 1))
  have hexpand : boundary (boundaryCube σ) = ∑ i : Fin (k + 2), ∑ j : Fin (k + 1), term i j := by
    unfold boundaryCube
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, map_sub, boundary_single, boundary_single, one_zsmul, one_zsmul]
    unfold boundaryCube
    rw [← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← smul_sub, ← mul_smul, ← pow_add]
  have hcancel : ∀ {a b : Fin (k + 1)}, a ≤ b → term b.succ a + term a.castSucc b = 0 := by
    intro a b hab
    simp only [term]
    rw [singularFace_singularFace σ hab true true,
      singularFace_singularFace σ hab false true,
      singularFace_singularFace σ hab true false,
      singularFace_singularFace σ hab false false]
    have hpow :
        (-1 : ℤ) ^ ((b.succ : ℕ) + (a : ℕ)) =
          -((-1 : ℤ) ^ ((a.castSucc : ℕ) + (b : ℕ))) := by
      simp only [Fin.val_succ, Fin.val_castSucc]
      rw [show b.val + 1 + a.val = (a.val + b.val) + 1 by omega, pow_succ]
      ring
    rw [hpow, neg_smul]
    set X := Finsupp.single (singularFace (singularFace σ a.castSucc true) b true) (1 : ℤ)
    set Y := Finsupp.single (singularFace (singularFace σ a.castSucc false) b true) (1 : ℤ)
    set Z := Finsupp.single (singularFace (singularFace σ a.castSucc true) b false) (1 : ℤ)
    set W := Finsupp.single (singularFace (singularFace σ a.castSucc false) b false) (1 : ℤ)
    have hswap : (X - Y) - (Z - W) = (X - Z) - (Y - W) := by abel
    rw [hswap, neg_add_cancel]
  rw [hexpand, ← Fintype.sum_prod_type']
  let S_lt : Finset (Fin (k + 2) × Fin (k + 1)) :=
    Finset.univ.filter fun p => (p.2 : ℕ) < (p.1 : ℕ)
  let S_le : Finset (Fin (k + 2) × Fin (k + 1)) :=
    Finset.univ.filter fun p => ¬ (p.2 : ℕ) < (p.1 : ℕ)
  have hsplit : (∑ p : Fin (k + 2) × Fin (k + 1), term p.1 p.2) =
      (∑ p ∈ S_lt, term p.1 p.2) + (∑ p ∈ S_le, term p.1 p.2) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun p : Fin (k + 2) × Fin (k + 1) => (p.2 : ℕ) < (p.1 : ℕ))
      (fun p => term p.1 p.2)).symm
  rw [hsplit]
  have hbij : (∑ p ∈ S_lt, term p.1 p.2) = ∑ p ∈ S_le, - term p.1 p.2 := by
    symm
    refine Finset.sum_bij
      (fun p hp => (p.2.succ, ⟨p.1.val, by
        simp only [S_le, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hp
        have := p.2.isLt; omega⟩))
      ?_ ?_ ?_ ?_
    · intro p hp
      simp only [S_lt, S_le, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hp ⊢
      simp only [Fin.val_succ]
      omega
    · intro p₁ _ p₂ _ heq
      simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_succ] at heq
      ext
      · exact heq.2
      · omega
    · intro q hq
      simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨(q.2.castSucc, ⟨q.1.val - 1, by have := q.1.isLt; omega⟩), ?_, ?_⟩
      · simp only [S_le, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Fin.val_castSucc]
        omega
      · ext
        · simp only [Fin.val_succ]; omega
        · rfl
    · intro p hp
      simp only [S_le, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hp
      let a : Fin (k + 1) := ⟨p.1.val, by have := p.2.isLt; omega⟩
      have ha : a.castSucc = p.1 := by ext; rfl
      have hab : a ≤ p.2 := Fin.le_def.mpr hp
      have hc := hcancel hab
      rw [ha] at hc
      exact (eq_neg_of_add_eq_zero_left hc).symm
  rw [hbij, Finset.sum_neg_distrib, neg_add_cancel]

/-- Theorem 5.1: boundary-of-boundary identity `∂(∂c) = 0` for any singular `(k+2)`-chain `c`.

Теорема 5.1: тождество границы от границы `∂(∂c) = 0` для любой цепи `c`. -/
theorem boundary_boundary {k m : ℕ} {A : Set (Fin m → ℝ)}
    (c : SingularChain (k + 2) m A) :
    boundary (boundary c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c₁ c₂ h₁ h₂ => simp [h₁, h₂]
  | single σ a =>
    rw [boundary_single, map_zsmul, boundary_boundaryCube, smul_zero]

end SingularStokes

end
