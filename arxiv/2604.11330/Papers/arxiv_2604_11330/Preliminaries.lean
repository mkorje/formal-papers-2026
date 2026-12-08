/-
Copyright 2026 Google LLC
Released under Apache 2.0 license as described in the file LICENSE.

Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandru Ghitza, Dhruv Gupta, Maximilian
   Kortge, "The solvability of the inverse volcano problem over non-prime finite fields",
   arXiv:2604.11330 (v2), https://arxiv.org/abs/2604.11330. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.NumberTheory.RamificationInertia.Inertia
public import Mathlib.RingTheory.RamificationInertia.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RingClass.Field
public import TauCeti.NumberTheory.Multiquadratic.Quadratic.Character
public import TauCeti.NumberTheory.NumberField.Global.Orders.Quadratic.OrderOfConductor

import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import PaperLib.NumberTheory.QuadraticOrder.ConductorLattice.Discriminant
import PaperLib.NumberTheory.QuadraticOrder.SingularPrime.Structure
import TauCeti.NumberTheory.FundamentalDiscriminant
import TauCeti.NumberTheory.NumberField.Quadratic.InfinitePlace
import TauCeti.NumberTheory.NumberField.Quadratic.RingOfIntegers
import TauCeti.NumberTheory.NumberField.Quadratic.TotalRamification
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Norm
import TauCeti.NumberTheory.RamificationInertia.Inert
import TauCeti.NumberTheory.RamificationInertia.Splitting
import TauCeti.RingTheory.Norm.Quadratic

/-!
# Preliminaries on Imaginary Quadratic Orders, Discriminant Bounds, and Residue Rings

This module formalizes Section 2.1, Section 2.2, Appendix A Lemma A.2, and Appendix B
Lemma B.1 and Corollary B.2 of Ghitza, Gupta, and Kortge (`arXiv:2604.11330v2`):

- **Section 2.1 (`subsect:prelim_orders`)**: Imaginary quadratic orders
  $\mathcal{O}_d = \mathbb{Z} + c_0 \ell^d \mathcal{O}_K$ of conductor $c_0 \ell^d$, their Picard
  (ideal class) groups $\mathrm{Cl}(\mathcal{O}_d) = \mathrm{Pic}(\mathcal{O}_d)$, ring class
  fields $H_d$, Artin reciprocity $\mathrm{Cl}(\mathcal{O}_d) \simeq \mathrm{Gal}(H_d/K)$, and
  inclusion monotonicity $\mathcal{O}_{d'} \subseteq \mathcal{O}_d$ and $H_d \subseteq H_{d'}$
  for $d \le d'$.
- **Section 2.2 (`noninteg_norm`, `disc_upper_bound`)**: Lemma 2.1 ($N(\alpha) \ge |D_0| / 4$ for
  $\alpha \in \mathcal{O}_0 \setminus \mathbb{Z}$, with Remark 2.2 for $\mathcal{O}_K$) and
  Proposition 2.3(a)–(b) (discriminant upper bounds $|D_0| \le 4 \ell^n - 1$ in the split case
  and classification of $(D_K, c_0)$ with $|D_0| \le 4 \ell$ in the principal ramified case).
- **Appendix A, Lemma A.2 (`order_mod_integer`)**: Ring isomorphism
  $\mathcal{O}_m / n \mathcal{O}_m \simeq \mathcal{O}_K / n \mathcal{O}_K$ and unit group
  isomorphism $(\mathcal{O}_m / n \mathcal{O}_m)^\times \simeq
  (\mathcal{O}_K / n \mathcal{O}_K)^\times$ when $\gcd(m, n) = 1$.
- **Appendix B, Lemma B.1 & Corollary B.2 (`inject_Z_to_OK`, `inject_Z_to_OK_gps`)**: Injective
  ring homomorphism $\mathbb{Z}/\ell^{\lceil d/e \rceil}\mathbb{Z} \hookrightarrow
  \mathcal{O}_K / \mathcal{L}^d$ (isomorphism when $\ell$ splits) and the induced injective
  homomorphism (isomorphism when $\ell$ splits) on unit groups.
-/

public section
noncomputable section

open Ideal Module NumberField NumberField.InfinitePlace Polynomial
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder
open TauCeti.ClassFieldTheory
open TauCeti.Multiquadratic (fundamentalDiscriminantChar isFundamentalDiscr_discr)
open scoped NumberField nonZeroDivisors

namespace Papers.arxiv_2604_11330

/-! ### Section 2.1: Prime decomposition and nested imaginary quadratic orders -/

/-- A rational prime `p` is *split* in a quadratic number field `K` if there are two prime ideals
of `𝓞 K` lying above `p`. -/
def IsPrimeSplitIn (K : Type*) [Field K] [NumberField K] (p : ℕ) : Prop :=
  ((Ideal.span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 K)).ncard = 2

/-- A rational prime `p` is *inert* in a quadratic number field `K` if `p` is unramified in `K` and
there is a unique prime ideal of `𝓞 K` lying above `p`. -/
def IsPrimeInertIn (K : Type*) [Field K] [NumberField K] (p : ℕ) : Prop :=
  p ∉ NumberField.ramifiedPrimes K ∧
    ((Ideal.span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 K)).ncard = 1

/-- A rational prime `p` is *ramified* in a number field `K` if `p ∈ NumberField.ramifiedPrimes K`.
-/
def IsPrimeRamifiedIn (K : Type*) [Field K] [NumberField K] (p : ℕ) : Prop :=
  p ∈ NumberField.ramifiedPrimes K

/-- Quadratic character criterion for `IsPrimeSplitIn`: `χ_{D_K}(p) = 1`. -/
theorem isPrimeSplitIn_iff_char_eq_one {K : Type*} [Field K] [NumberField K]
    (hK : finrank ℚ K = 2) (p : ℕ) [Fact p.Prime] :
    IsPrimeSplitIn K p ↔
      fundamentalDiscriminantChar (NumberField.discr K) (isFundamentalDiscr_discr hK) p = 1 :=
  (TauCeti.Multiquadratic.fundamentalDiscriminantChar_discr_eq_one_iff hK p).symm

/-- Quadratic character criterion for `IsPrimeInertIn`: `χ_{D_K}(p) = -1`. -/
theorem isPrimeInertIn_iff_char_eq_neg_one {K : Type*} [Field K] [NumberField K]
    (hK : finrank ℚ K = 2) (p : ℕ) [Fact p.Prime] :
    IsPrimeInertIn K p ↔
      fundamentalDiscriminantChar (NumberField.discr K) (isFundamentalDiscr_discr hK) p = -1 :=
  (TauCeti.Multiquadratic.fundamentalDiscriminantChar_discr_eq_neg_one_iff hK p).symm

/-- Quadratic character criterion for `IsPrimeRamifiedIn`: `χ_{D_K}(p) = 0`. -/
theorem isPrimeRamifiedIn_iff_char_eq_zero {K : Type*} [Field K] [NumberField K]
    (hK : finrank ℚ K = 2) (p : ℕ) [Fact p.Prime] :
    IsPrimeRamifiedIn K p ↔
      fundamentalDiscriminantChar (NumberField.discr K) (isFundamentalDiscr_discr hK) p = 0 :=
  (TauCeti.Multiquadratic.fundamentalDiscriminantChar_discr_eq_zero_iff hK p).symm

/-- Decomposition trichotomy for a rational prime `p` in a quadratic field `K`: `p` is either
split, inert, or ramified. -/
theorem prime_decomposition_trichotomy {K : Type*} [Field K] [NumberField K]
    (hK : finrank ℚ K = 2) (p : ℕ) [Fact p.Prime] :
    IsPrimeSplitIn K p ∨ IsPrimeInertIn K p ∨ IsPrimeRamifiedIn K p := by
  set χ := fundamentalDiscriminantChar (NumberField.discr K) (isFundamentalDiscr_discr hK)
  have hval : χ p = 0 ∨ χ p = 1 ∨ χ p = -1 := by
    have hq :=
      TauCeti.Multiquadratic.fundamentalDiscriminantChar_isQuadratic (isFundamentalDiscr_discr hK)
    rcases hq (p : ZMod (NumberField.discr K).natAbs) with h0 | h1 | hm1
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr hm1)
  rcases hval with h0 | h1 | hm1
  · exact Or.inr (Or.inr ((isPrimeRamifiedIn_iff_char_eq_zero hK p).mpr h0))
  · exact Or.inl ((isPrimeSplitIn_iff_char_eq_one hK p).mpr h1)
  · exact Or.inr (Or.inl ((isPrimeInertIn_iff_char_eq_neg_one hK p).mpr hm1))

/-- A split prime is not ramified. -/
theorem not_isPrimeRamifiedIn_of_isPrimeSplitIn {K : Type*} [Field K] [NumberField K]
    (hK : finrank ℚ K = 2) {p : ℕ} [Fact p.Prime] (hs : IsPrimeSplitIn K p) :
    ¬ IsPrimeRamifiedIn K p := by
  rw [isPrimeSplitIn_iff_char_eq_one hK p] at hs
  rw [isPrimeRamifiedIn_iff_char_eq_zero hK p, hs]
  decide

/-- Positivity helper `NeZero (c₀ * ℓ ^ d)` for the conductor $c_0 \ell^d$ of $\mathcal{O}_d$. -/
instance instNeZeroMulPow (c₀ ℓ d : ℕ) [NeZero c₀] [NeZero ℓ] : NeZero (c₀ * ℓ ^ d) :=
  ⟨mul_ne_zero (NeZero.ne c₀) (pow_ne_zero d (NeZero.ne ℓ))⟩

/-- Section 2.1 (`main.tex:229`): The order $\mathcal{O}_d = \mathbb{Z} + c_0 \ell^d \mathcal{O}_K$
of conductor $c_0 \ell^d$ in a number field $K$. -/
abbrev orderAtDepth (K : Type*) [Field K] [NumberField K] (c₀ ℓ d : ℕ) [NeZero c₀] [NeZero ℓ] :
    NumberFieldOrder K :=
  intAddMulOrder K (c₀ * ℓ ^ d)

/-- At depth $d = 0$, $\mathcal{O}_0$ is the order $\mathbb{Z} + c_0 \mathcal{O}_K$ of conductor
$c_0$. -/
@[simp]
theorem orderAtDepth_zero (K : Type*) [Field K] [NumberField K] (c₀ ℓ : ℕ) [NeZero c₀]
    [NeZero ℓ] : orderAtDepth K c₀ ℓ 0 = intAddMulOrder K c₀ := by
  simp [orderAtDepth]

/-- The index $[\mathcal{O}_K : \mathcal{O}_d]$ in a quadratic field $K$ is $c_0 \ell^d$. -/
@[simp]
theorem index_orderAtDepth {K : Type*} [Field K] [NumberField K] (hK : finrank ℚ K = 2)
    (c₀ ℓ d : ℕ) [NeZero c₀] [NeZero ℓ] :
    (orderAtDepth K c₀ ℓ d).index = c₀ * ℓ ^ d := by
  rw [orderAtDepth, index_intAddMulOrder, hK]
  simp

/-- The conductor ideal of $\mathcal{O}_d$ in a quadratic field $K$ is $c_0 \ell^d \mathcal{O}_K$.
-/
theorem conductor_orderAtDepth {K : Type*} [Field K] [NumberField K] (hK : finrank ℚ K = 2)
    (c₀ ℓ d : ℕ) [NeZero c₀] [NeZero ℓ] :
    (orderAtDepth K c₀ ℓ d).conductor = Ideal.span {((c₀ * ℓ ^ d : ℕ) : 𝓞 K)} :=
  conductor_intAddMulOrder hK (c₀ * ℓ ^ d)

/-- The discriminant $D_d$ of $\mathcal{O}_d$ in a quadratic field $K$ is
$(c_0 \ell^d)^2 D_K$. -/
theorem discr_orderAtDepth {K : Type*} [Field K] [NumberField K] (hK : finrank ℚ K = 2)
    (c₀ ℓ d : ℕ) [NeZero c₀] [NeZero ℓ] :
    (orderAtDepth K c₀ ℓ d).discr = ((c₀ * ℓ ^ d : ℕ) : ℤ) ^ 2 * NumberField.discr K :=
  discr_intAddMulOrder_of_finrank_eq_two hK (c₀ * ℓ ^ d)

/-- Section 2.1 (`main.tex:240`): For $d' \ge d$, $\mathcal{O}_{d'} \subseteq \mathcal{O}_d$. -/
theorem orderAtDepth_le_of_le {K : Type*} [Field K] [NumberField K] (hK : finrank ℚ K = 2)
    (c₀ ℓ : ℕ) [NeZero c₀] [NeZero ℓ] {d d' : ℕ} (hdd' : d ≤ d') :
    (orderAtDepth K c₀ ℓ d').toSubalgebra ≤ (orderAtDepth K c₀ ℓ d).toSubalgebra := by
  rw [orderAtDepth, orderAtDepth, intAddMulOrder_le_intAddMulOrder_iff (by omega)]
  exact mul_dvd_mul_left c₀ (pow_dvd_pow ℓ hdd')

/-- Section 2.1 (`main.tex:235`): The ring class field $H_d$ of $\mathcal{O}_d$. -/
abbrev ringClassFieldAtDepth (K : Type) [Field K] [NumberField K] (c₀ ℓ d : ℕ) [NeZero c₀]
    [NeZero ℓ] : IntermediateField K (SeparableClosure K) :=
  ringClassField (orderAtDepth K c₀ ℓ d)

/-- Section 2.1 (`main.tex:237`): Every prime of $K$ that does not divide $c_0 \ell^d \mathcal{O}_K$
is unramified in $H_d$. -/
theorem isUnramifiedAt_ringClassFieldAtDepth {K : Type} [Field K] [NumberField K]
    (hK : finrank ℚ K = 2) (c₀ ℓ d : ℕ) [NeZero c₀] [NeZero ℓ]
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
    (hv : ¬ v.asIdeal ∣ Ideal.span {((c₀ * ℓ ^ d : ℕ) : 𝓞 K)})
    (Q : Ideal (𝓞 (ringClassFieldAtDepth K c₀ ℓ d))) [Q.IsPrime] [Q.LiesOver v.asIdeal] :
    Algebra.IsUnramifiedAt (𝓞 K) Q := by
  rw [← conductor_orderAtDepth hK c₀ ℓ d] at hv
  exact isUnramifiedAt_ringClassField (orderAtDepth K c₀ ℓ d) hv Q

/-- Section 2.1 (`main.tex:238`): Canonical Artin reciprocity isomorphism
$\mathrm{Cl}(\mathcal{O}_d) \simeq \mathrm{Gal}(H_d / K)$. -/
abbrev ringClassArtinEquivAtDepth (K : Type) [Field K] [NumberField K] (c₀ ℓ d : ℕ) [NeZero c₀]
    [NeZero ℓ] :
    Pic (orderAtDepth K c₀ ℓ d) ≃* Gal(ringClassFieldAtDepth K c₀ ℓ d/K) :=
  ringClassArtinEquiv (orderAtDepth K c₀ ℓ d)

/-- Section 2.1 (`main.tex:240`): For $d' \ge d$, $H_d \subseteq H_{d'}$. -/
theorem ringClassFieldAtDepth_mono {K : Type} [Field K] [NumberField K] (hK : finrank ℚ K = 2)
    (c₀ ℓ : ℕ) [NeZero c₀] [NeZero ℓ] {d d' : ℕ} (hdd' : d ≤ d') :
    ringClassFieldAtDepth K c₀ ℓ d ≤ ringClassFieldAtDepth K c₀ ℓ d' :=
  ringClassField_le_ringClassField (orderAtDepth_le_of_le hK c₀ ℓ hdd')

/-! ### Section 2.2: Discriminant upper bounds (Lemma 2.1, Remark 2.2, Proposition 2.3) -/

/-- Every imaginary quadratic number field has strictly negative field discriminant $D_K < 0$. -/
theorem discr_neg_of_isTotallyComplex {K : Type*} [Field K] [NumberField K]
    (hK : finrank ℚ K = 2) [IsTotallyComplex K] : NumberField.discr K < 0 := by
  have hc : nrComplexPlaces K = 1 := by
    have := IsTotallyComplex.finrank (K := K)
    omega
  have hodd : ¬ Even (nrComplexPlaces K) := by rw [hc]; decide
  rw [even_nrComplexPlaces_iff_zero_lt_discr] at hodd
  exact lt_of_le_of_ne (not_lt.mp hodd) (NumberField.discr_ne_zero K)

/-- Every order in an imaginary quadratic number field has strictly negative discriminant. -/
theorem discr_order_neg_of_isTotallyComplex {K : Type*} [Field K] [NumberField K]
    (hK : finrank ℚ K = 2) [IsTotallyComplex K] (O : NumberFieldOrder K) : O.discr < 0 := by
  rw [O.discr_eq_index_sq_mul]
  have hidx : 0 < O.index := Nat.pos_of_ne_zero O.index_ne_zero
  have hsq : (0 : ℤ) < (O.index : ℤ) ^ 2 := sq_pos_of_pos (by exact_mod_cast hidx)
  exact mul_neg_of_pos_of_neg hsq (discr_neg_of_isTotallyComplex hK)

/-- Linear expansion in a quadratic ring generated by `g` with `g * g = r • g + s • 1`. -/
private theorem exists_int_linear_of_mem_adjoin_quadratic {R : Type*} [CommRing R] {g : R}
    {r s : ℤ} (hg : g * g = r • g + s • (1 : R)) {y : R} (hy : y ∈ Algebra.adjoin ℤ {g}) :
    ∃ k l : ℤ, y = k • (1 : R) + l • g := by
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨0, 1, by simp⟩
  | algebraMap c =>
    exact ⟨c, 0, by simp⟩
  | add x₁ x₂ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨k₁, l₁, rfl⟩
    rcases ih₂ with ⟨k₂, l₂, rfl⟩
    refine ⟨k₁ + k₂, l₁ + l₂, ?_⟩
    simp [add_smul, add_add_add_comm]
  | mul x₁ x₂ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨k₁, l₁, rfl⟩
    rcases ih₂ with ⟨k₂, l₂, rfl⟩
    refine ⟨k₁ * k₂ + l₁ * l₂ * s, k₁ * l₂ + l₁ * k₂ + l₁ * l₂ * r, ?_⟩
    simp only [zsmul_eq_mul, Int.cast_add, Int.cast_mul] at hg ⊢
    linear_combination (l₁ : R) * (l₂ : R) * hg

/-- Exact trace–discriminant norm identity (`main.tex:259`): for any order `O` in an imaginary
quadratic field `K` and any `α ∈ O \ ℤ`, there exists `b : ℤ` with `b ≠ 0` such that
`4 * N(α) = Tr(α)² + b² * |O.discr|`. -/
theorem exists_four_mul_norm_eq_trace_sq_add_mul_abs_discr {K : Type*} [Field K] [NumberField K]
    (hK : finrank ℚ K = 2) [IsTotallyComplex K] (O : NumberFieldOrder K) {α : K}
    (hα : α ∈ O.toSubalgebra) (hαZ : α ∉ Set.range (Int.cast : ℤ → K)) :
    ∃ b : ℤ, b ≠ 0 ∧
      4 * Algebra.norm ℚ α =
        (Algebra.trace ℚ K α) ^ 2 + ((b ^ 2 * |O.discr| : ℤ) : ℚ) := by
  have hOeq := eq_intAddMulOrder_index hK O
  set f := O.index
  have hα' : α ∈ (intAddMulOrder K f).toSubalgebra := hOeq ▸ hα
  rcases mem_intAddMulOrder.mp hα' with ⟨a, y, rfl⟩
  have hOdiscr : O.discr = (f : ℤ) ^ 2 * NumberField.discr K := O.discr_eq_index_sq_mul
  have hODneg : O.discr < 0 := discr_order_neg_of_isTotallyComplex hK O
  have : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
  obtain ⟨θ, d, hmin, hgen, hsf, _⟩ :=
    NumberField.exists_minpoly_eq_X_sq_sub_C_and_adjoin_eq_top_of_isTotallyComplex hK
  have hθsq : (θ : K) ^ 2 = (d : K) := coe_gen_sq hmin
  have hθtr : Algebra.trace ℚ K (θ : K) = 0 := trace_gen_eq_zero hmin
  have hθnotmem : (θ : K) ∉ Set.range (algebraMap ℚ K) := gen_notMem_range hmin
  have hθquad : (θ : K) ^ 2 + algebraMap ℚ K 0 * (θ : K) + algebraMap ℚ K (-(d : ℚ)) = 0 := by
    rw [map_zero, zero_mul, add_zero, map_neg, map_intCast, hθsq, add_neg_cancel]
  have hθnorm : Algebra.norm ℚ (θ : K) = -(d : ℚ) :=
    Algebra.IsQuadraticExtension.norm_eq_of_sq_add_mul_add_eq_zero hθnotmem hθquad
  by_cases hd4 : d % 4 = 1
  · have hDK : NumberField.discr K = d :=
      NumberField.discr_eq_of_squarefree_of_mod_four_eq_one hmin hgen hsf hd4
    set ω := NumberField.halfGen hmin hd4
    have hωtop : Algebra.adjoin ℤ {ω} = ⊤ :=
      NumberField.adjoin_halfGen_eq_top_of_mod_four_eq_one hmin hgen hsf hd4
    have h4 : 4 * ((d - 1) / 4) = d - 1 := by omega
    have h4K : (4 : K) * (((d - 1) / 4 : ℤ) : K) = (d : K) - 1 := by exact_mod_cast h4
    have hωK : algebraMap (𝓞 K) K ω = (1 + (θ : K)) / 2 := by
      rw [← RingOfIntegers.coe_eq_algebraMap]
      exact NumberField.coe_halfGen hmin hd4
    have hωsq : ω * ω = (1 : ℤ) • ω + ((d - 1) / 4 : ℤ) • (1 : 𝓞 K) := by
      apply RingOfIntegers.coe_injective
      simp only [zsmul_eq_mul, map_mul, map_add, map_one, map_intCast, hωK]
      linear_combination (1 / 4 : K) * hθsq - (1 / 4 : K) * h4K
    obtain ⟨k, l, hy⟩ := exists_int_linear_of_mem_adjoin_quadratic hωsq
      (hωtop.symm ▸ Algebra.mem_top : y ∈ Algebra.adjoin ℤ {ω})
    have hyK : (y : K) = (k : K) + (l : K) * ((1 + (θ : K)) / 2) := by
      have hmap := congrArg (algebraMap (𝓞 K) K) hy
      simp only [zsmul_eq_mul, map_add, map_mul, map_one, map_intCast, hωK] at hmap
      rw [RingOfIntegers.coe_eq_algebraMap, hmap]
      ring
    have hl : l ≠ 0 := by
      rintro rfl
      apply hαZ
      refine ⟨a + (f : ℤ) * k, ?_⟩
      rw [hyK]
      push_cast
      ring
    refine ⟨l, hl, ?_⟩
    set u : ℚ := (2 * ((a : ℚ) + (f : ℚ) * (k : ℚ)) + (f : ℚ) * (l : ℚ)) / 2
    set v : ℚ := ((f : ℚ) * (l : ℚ)) / 2
    have hcoords : (a : K) + (f : K) * (y : K) =
        algebraMap ℚ K u + algebraMap ℚ K v * (θ : K) := by
      rw [hyK, eq_ratCast, eq_ratCast]
      simp only [u, v, Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_intCast,
        Rat.cast_natCast, Rat.cast_ofNat]
      ring
    have htr : Algebra.trace ℚ K ((a : K) + (f : K) * (y : K)) = 2 * u := by
      rw [hcoords,
        Algebra.IsQuadraticExtension.trace_algebraMap_add_algebraMap_mul ℚ K v u (θ : K), hθtr]
      ring
    have hnm : Algebra.norm ℚ ((a : K) + (f : K) * (y : K)) = u ^ 2 - (d : ℚ) * v ^ 2 := by
      rw [hcoords,
        Algebra.IsQuadraticExtension.norm_algebraMap_add_algebraMap_mul ℚ K v u (θ : K),
        hθtr, hθnorm]
      ring
    rw [hnm, htr, abs_of_neg hODneg, hOdiscr, hDK]
    simp only [u, v]
    push_cast
    ring
  · have hDK : NumberField.discr K = 4 * d :=
      NumberField.discr_eq_four_mul_of_mod_four_ne_one hmin hgen hsf hd4
    have hθtop : Algebra.adjoin ℤ {θ} = ⊤ :=
      NumberField.adjoin_gen_eq_top_of_mod_four_ne_one hmin hgen hsf hd4
    have hθmul : θ * θ = (0 : ℤ) • θ + d • (1 : 𝓞 K) := by
      apply RingOfIntegers.coe_injective
      simp only [zsmul_eq_mul, map_mul, map_add, map_one, map_intCast,
        ← RingOfIntegers.coe_eq_algebraMap]
      linear_combination hθsq
    obtain ⟨k, l, hy⟩ := exists_int_linear_of_mem_adjoin_quadratic hθmul
      (hθtop.symm ▸ Algebra.mem_top : y ∈ Algebra.adjoin ℤ {θ})
    have hyK : (y : K) = (k : K) + (l : K) * (θ : K) := by
      have hmap := congrArg (algebraMap (𝓞 K) K) hy
      simp only [zsmul_eq_mul, map_add, map_mul, map_one, map_intCast,
        ← RingOfIntegers.coe_eq_algebraMap] at hmap
      rw [hmap]
      ring
    have hl : l ≠ 0 := by
      rintro rfl
      apply hαZ
      refine ⟨a + (f : ℤ) * k, ?_⟩
      rw [hyK]
      push_cast
      ring
    refine ⟨l, hl, ?_⟩
    set u : ℚ := (a : ℚ) + (f : ℚ) * (k : ℚ)
    set v : ℚ := (f : ℚ) * (l : ℚ)
    have hcoords : (a : K) + (f : K) * (y : K) =
        algebraMap ℚ K u + algebraMap ℚ K v * (θ : K) := by
      rw [hyK, eq_ratCast, eq_ratCast]
      simp only [u, v, Rat.cast_add, Rat.cast_mul, Rat.cast_intCast, Rat.cast_natCast]
      ring
    have htr : Algebra.trace ℚ K ((a : K) + (f : K) * (y : K)) = 2 * u := by
      rw [hcoords,
        Algebra.IsQuadraticExtension.trace_algebraMap_add_algebraMap_mul ℚ K v u (θ : K), hθtr]
      ring
    have hnm : Algebra.norm ℚ ((a : K) + (f : K) * (y : K)) = u ^ 2 - (d : ℚ) * v ^ 2 := by
      rw [hcoords,
        Algebra.IsQuadraticExtension.norm_algebraMap_add_algebraMap_mul ℚ K v u (θ : K),
        hθtr, hθnorm]
      ring
    rw [hnm, htr, abs_of_neg hODneg, hOdiscr, hDK]
    simp only [u, v]
    push_cast
    ring

/-- **Lemma 2.1 (`noninteg_norm`, `main.tex:249-251`)**: For any order $\mathcal{O}_0$ in an
imaginary quadratic field $K$ and any $\alpha \in \mathcal{O}_0 \setminus \mathbb{Z}$,
$N(\alpha) \ge |D_0| / 4$. -/
theorem noninteg_norm {K : Type*} [Field K] [NumberField K] (hK : finrank ℚ K = 2)
    [IsTotallyComplex K] (O₀ : NumberFieldOrder K) {α : K}
    (hα : α ∈ O₀.toSubalgebra) (hαZ : α ∉ Set.range (Int.cast : ℤ → K)) :
    (|O₀.discr| : ℚ) / 4 ≤ Algebra.norm ℚ α := by
  obtain ⟨b, hb, heq⟩ := exists_four_mul_norm_eq_trace_sq_add_mul_abs_discr hK O₀ hα hαZ
  have hb2 : (1 : ℤ) ≤ b ^ 2 := by
    have : 0 < b ^ 2 := sq_pos_of_ne_zero hb
    omega
  have hD0 : (0 : ℤ) ≤ |O₀.discr| := abs_nonneg _
  have hmul : (|O₀.discr| : ℚ) ≤ ((b ^ 2 * |O₀.discr| : ℤ) : ℚ) := by
    exact_mod_cast le_mul_of_one_le_left hD0 hb2
  have htr2 : (0 : ℚ) ≤ (Algebra.trace ℚ K α) ^ 2 := sq_nonneg _
  linarith

/-- **Remark 2.2 (`main.tex:263-265`, Boyd Lemma 1)**: Special case $\mathcal{O}_0 = \mathcal{O}_K$
of Lemma 2.1: for $\alpha \in \mathcal{O}_K \setminus \mathbb{Z}$, $N(\alpha) \ge |D_K| / 4$. -/
theorem noninteg_norm_maximal {K : Type*} [Field K] [NumberField K] (hK : finrank ℚ K = 2)
    [IsTotallyComplex K] {α : K} (hα : α ∈ (maximalNumberFieldOrder K).toSubalgebra)
    (hαZ : α ∉ Set.range (Int.cast : ℤ → K)) :
    (|NumberField.discr K| : ℚ) / 4 ≤ Algebra.norm ℚ α := by
  have h := noninteg_norm hK (maximalNumberFieldOrder K) hα hαZ
  rwa [discr_maximal] at h

/-- In an imaginary quadratic field, the integral norm of every algebraic integer is nonnegative. -/
theorem norm_nonneg_of_isTotallyComplex {K : Type*} [Field K] [NumberField K]
    (hK : finrank ℚ K = 2) [IsTotallyComplex K] (β : 𝓞 K) : 0 ≤ Algebra.norm ℤ β := by
  by_cases hZ : (β : K) ∈ Set.range (Int.cast : ℤ → K)
  · rcases hZ with ⟨m, hm⟩
    have hβ : β = (m : 𝓞 K) := RingOfIntegers.coe_injective (by simpa using hm.symm)
    subst hβ
    have hnm : Algebra.norm ℤ (m : 𝓞 K) = m ^ 2 := by
      simpa [RingOfIntegers.rank K, hK] using Algebra.norm_algebraMap (S := 𝓞 K) m
    rw [hnm]
    exact sq_nonneg m
  · have hmem : (β : K) ∈ (maximalNumberFieldOrder K).toSubalgebra := by
      rw [maximalNumberFieldOrder_toSubalgebra]
      exact β.2
    have hle := noninteg_norm_maximal hK hmem hZ
    have hpos : (0 : ℚ) ≤ (|NumberField.discr K| : ℚ) / 4 := by positivity
    have hQ : (0 : ℚ) ≤ Algebra.norm ℚ (β : K) := le_trans hpos hle
    rw [← Algebra.coe_norm_int] at hQ
    exact_mod_cast hQ

/-- Any prime ideal `L` of an order `O` in a quadratic field `K` containing a prime `ℓ` coprime to
`O.index` is an invertible fractional ideal of `O`. -/
theorem isUnit_coeIdeal_of_prime_over_coprime {K : Type*} [Field K] [NumberField K]
    (hK : finrank ℚ K = 2) (O : NumberFieldOrder K) {ℓ : ℕ} [Fact ℓ.Prime]
    (hcop : Nat.Coprime O.index ℓ) (L : Ideal O.toSubalgebra) [L.IsPrime]
    (hℓL : (ℓ : O.toSubalgebra) ∈ L) :
    IsUnit (L : FractionalIdeal O.toSubalgebra⁰ K) := by
  rw [isUnit_coeIdeal_iff_not_dvd_index_of_natCast_mem hK O hℓL]
  intro hdvd
  have h1 : ℓ ∣ Nat.gcd O.index ℓ := Nat.dvd_gcd hdvd dvd_rfl
  rw [hcop] at h1
  exact (Fact.out : ℓ.Prime).not_dvd_one h1

/-- The Picard class `[L] ∈ Pic O` of an ideal `L` of `O` (equal to `1` if `L` is not invertible).
-/
def picClassOfIdeal {K : Type*} [Field K] [NumberField K] (O : NumberFieldOrder K)
    (L : Ideal O.toSubalgebra) : Pic O := by
  classical
  exact if h : IsUnit (L : FractionalIdeal O.toSubalgebra⁰ K) then O.mkPic h.unit else 1

/-- Evaluation of `picClassOfIdeal` on an invertible ideal `L`. -/
theorem picClassOfIdeal_of_isUnit {K : Type*} [Field K] [NumberField K] (O : NumberFieldOrder K)
    (L : Ideal O.toSubalgebra) (hu : IsUnit (L : FractionalIdeal O.toSubalgebra⁰ K)) :
    picClassOfIdeal O L = O.mkPic hu.unit := by
  simp only [picClassOfIdeal, hu, ↓reduceDIte]

/-- Section 2.2 (`main.tex:247`): $\mathrm{ord}(\mathcal{L})$, the order of an invertible ideal
$\mathcal{L}$ of $\mathcal{O}_0$ in the class group $\mathrm{Cl}(\mathcal{O}_0)$. -/
def ordIdeal {K : Type*} [Field K] [NumberField K] (O : NumberFieldOrder K)
    (L : Ideal O.toSubalgebra) : ℕ :=
  orderOf (picClassOfIdeal O L)

/-- Transporting an ideal `L` of `O.toSubalgebra` containing `ℓ` (with `gcd(O.index, ℓ) = 1`)
to `O.integralIdealsAwayConductor`. -/
def toAwayConductorOfNatCastMem {K : Type*} [Field K] [NumberField K]
    (hK : finrank ℚ K = 2) (O : NumberFieldOrder K) {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    (hcop : Nat.Coprime O.index ℓ) (L : Ideal O.toSubalgebra) (hℓL : (ℓ : O.toSubalgebra) ∈ L) :
    O.integralIdealsAwayConductor := by
  let I : Ideal O.toRingOfIntegers := L.comap O.toRingOfIntegersEquiv.toRingHom
  refine ⟨I, O.mem_integralIdealsAwayConductor_iff.mpr ⟨?_, ?_⟩⟩
  · intro hbot
    have hmem : (ℓ : O.toRingOfIntegers) ∈ I := by
      change O.toRingOfIntegersEquiv (ℓ : O.toRingOfIntegers) ∈ L
      simpa using hℓL
    rw [hbot, Ideal.mem_bot] at hmem
    have h0 : (ℓ : K) = 0 := by
      have := congrArg (fun x : O.toRingOfIntegers ↦ ((x : 𝓞 K) : K)) hmem
      simpa using this
    exact hℓ.out.ne_zero (Nat.cast_eq_zero.mp h0)
  · rw [Ideal.eq_top_iff_one]
    have hOeq := eq_intAddMulOrder_index hK O
    set f := O.index
    have hcond : O.conductor = Ideal.span {((f : ℕ) : 𝓞 K)} := by
      conv_lhs => rw [hOeq]
      exact conductor_intAddMulOrder hK f
    have hfmem : (f : O.toRingOfIntegers) ∈
        O.conductor.comap (O.toRingOfIntegers.val : O.toRingOfIntegers →+* 𝓞 K) := by
      rw [Ideal.mem_comap, hcond]
      simp
    have hℓmem : (ℓ : O.toRingOfIntegers) ∈ I := by
      change O.toRingOfIntegersEquiv (ℓ : O.toRingOfIntegers) ∈ L
      simpa using hℓL
    have hbez := Nat.gcd_eq_gcd_ab f ℓ
    rw [hcop] at hbez
    have h1 : (1 : O.toRingOfIntegers) =
        (ℓ : O.toRingOfIntegers) * (Nat.gcdB f ℓ : O.toRingOfIntegers) +
          (f : O.toRingOfIntegers) * (Nat.gcdA f ℓ : O.toRingOfIntegers) := by
      have hbez' : (1 : ℤ) = (ℓ : ℤ) * Nat.gcdB f ℓ + (f : ℤ) * Nat.gcdA f ℓ := by
        push_cast at hbez
        linarith only [hbez]
      exact_mod_cast hbez'
    rw [h1]
    exact Submodule.add_mem_sup (Ideal.mul_mem_right _ _ hℓmem) (Ideal.mul_mem_right _ _ hfmem)

/-- For a prime ideal `L` of `O` above a prime `ℓ` coprime to `O.index`, `picClassOfIdeal O L`
agrees with `O.picClass` of the extended ideal in `𝓞 K`. -/
theorem picClassOfIdeal_eq_picClass {K : Type*} [Field K] [NumberField K]
    (hK : finrank ℚ K = 2) (O : NumberFieldOrder K) {ℓ : ℕ} [Fact ℓ.Prime]
    (hcop : Nat.Coprime O.index ℓ) (L : Ideal O.toSubalgebra) [L.IsPrime]
    (hℓL : (ℓ : O.toSubalgebra) ∈ L) :
    picClassOfIdeal O L =
      O.picClass (O.integralIdealsAwayConductorEquiv
        (toAwayConductorOfNatCastMem hK O hcop L hℓL)) := by
  have hu := isUnit_coeIdeal_of_prime_over_coprime hK O hcop L hℓL
  rw [picClass_integralIdealsAwayConductorEquiv, picClassOfIdeal_of_isUnit O L hu]
  congr 1
  apply Units.ext
  rw [coe_integralIdealsAwayConductorToInvertible_apply, IsUnit.unit_spec]
  congr 1
  have hmap : ((L.comap O.toRingOfIntegersEquiv.toRingHom).map O.toRingOfIntegersEquiv :
      Ideal O.toSubalgebra) = L :=
    Ideal.map_comap_of_surjective O.toRingOfIntegersEquiv O.toRingOfIntegersEquiv.surjective L
  exact hmap.symm

/-- Absolute norm of `m 𝓞 K` in a quadratic number field `K`. -/
private theorem absNorm_span_natCast_quadratic {K : Type*} [Field K] [NumberField K]
    (hK : finrank ℚ K = 2) (m : ℕ) :
    Ideal.absNorm (Ideal.span {(m : 𝓞 K)}) = m ^ 2 := by
  rw [Ideal.absNorm_span_singleton]
  have hnm : Algebra.norm ℤ (m : 𝓞 K) = (m : ℤ) ^ 2 := by
    simpa [RingOfIntegers.rank K, hK] using Algebra.norm_algebraMap (S := 𝓞 K) (m : ℤ)
  rw [hnm]
  simp

/-- If `a * b = p ^ 2` for a prime `p` with `1 < a` and `1 < b`, then `a = p` and `b = p`. -/
private theorem eq_prime_of_mul_eq_sq {a b p : ℕ} (hp : p.Prime) (ha : 1 < a) (hb : 1 < b)
    (hab : a * b = p ^ 2) : a = p ∧ b = p := by
  have hdvd : a ∣ p ^ 2 := ⟨b, hab.symm⟩
  rcases (Nat.dvd_prime_pow hp).mp hdvd with ⟨i, hi, rfl⟩
  interval_cases i
  · simp at ha
  · refine ⟨pow_one p, ?_⟩
    simp only [pow_one] at hab
    have hp0 : 0 < p := hp.pos
    nlinarith
  · exfalso
    have hb1 : b = 1 := by
      have hp2 : 0 < p ^ 2 := pow_pos hp.pos 2
      nlinarith
    omega

/-- Any ideal of `𝓞 K` whose absolute norm is prime is maximal (hence prime). -/
private theorem isMaximal_of_absNorm_prime {K : Type*} [Field K] [NumberField K]
    {J : Ideal (𝓞 K)} {p : ℕ} (hp : p.Prime) (hJ : Ideal.absNorm J = p) : J.IsMaximal := by
  have hne_top : J ≠ ⊤ := by
    rw [ne_eq, ← Ideal.absNorm_eq_one_iff, hJ]
    exact hp.ne_one
  obtain ⟨M, hMmax, hJM⟩ := Ideal.exists_le_maximal J hne_top
  obtain ⟨C, hJMC⟩ := Ideal.dvd_iff_le.mpr hJM
  have hnorm : p = Ideal.absNorm M * Ideal.absNorm C := by
    rw [← hJ, hJMC, map_mul]
  have hM_ne1 : Ideal.absNorm M ≠ 1 := by
    rw [ne_eq, Ideal.absNorm_eq_one_iff]
    exact hMmax.ne_top
  have hM_dvd : Ideal.absNorm M ∣ p := ⟨Ideal.absNorm C, hnorm⟩
  have hM_eq : Ideal.absNorm M = p := (hp.eq_one_or_self_of_dvd _ hM_dvd).resolve_left hM_ne1
  have hC1 : Ideal.absNorm C = 1 := by
    have hp0 : 0 < p := hp.pos
    nlinarith
  rw [Ideal.absNorm_eq_one_iff] at hC1
  rw [hJMC, hC1, Ideal.mul_top]
  exact hMmax

/-- A maximal ideal `J` of `𝓞 K` containing `(p : 𝓞 K)` for a prime `p` lies in `primesOver`. -/
private theorem mem_primesOver_of_natCast_mem {K : Type*} [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime) {J : Ideal (𝓞 K)} (hJmax : J.IsMaximal) (hpJ : (p : 𝓞 K) ∈ J) :
    J ∈ (Ideal.span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 K) := by
  have : J.IsPrime := hJmax.isPrime
  have hPmax : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
  have hle : (Ideal.span {(p : ℤ)} : Ideal ℤ) ≤ J.comap (algebraMap ℤ (𝓞 K)) := by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
    simpa using hpJ
  have hcomap_ne_top : J.comap (algebraMap ℤ (𝓞 K)) ≠ ⊤ := by
    intro htop
    apply hJmax.ne_top
    rw [Ideal.eq_top_iff_one] at htop ⊢
    rw [Ideal.mem_comap, map_one] at htop
    exact htop
  have hover : J.LiesOver (Ideal.span {(p : ℤ)} : Ideal ℤ) :=
    ⟨hPmax.eq_of_le hcomap_ne_top hle⟩
  exact ⟨inferInstance, hover⟩

/-- **Proposition 2.3(a) (`disc_upper_bound-split`, `main.tex:270-271`)**: Let $\mathcal{O}_0$ be
the order of conductor $c_0$ coprime to $\ell$ in an imaginary quadratic field $K$. If
$\ell \mathcal{O}_0 = \mathcal{L} \bar{\mathcal{L}}$ with $\mathcal{L} \ne \bar{\mathcal{L}}$ prime
ideals of $\mathcal{O}_0$ and $\mathrm{ord}(\mathcal{L}) = n$, then $|D_0| \le 4 \ell^n - 1$. -/
theorem disc_upper_bound_split {K : Type*} [Field K] [NumberField K] (hK : finrank ℚ K = 2)
    [IsTotallyComplex K] {c₀ ℓ n : ℕ} [NeZero c₀] [hℓ : Fact ℓ.Prime] (hcop : Nat.Coprime c₀ ℓ)
    (L Lbar : Ideal (intAddMulOrder K c₀).toSubalgebra) [L.IsPrime] [Lbar.IsPrime]
    (hne : L ≠ Lbar)
    (hfac : Ideal.span {(ℓ : (intAddMulOrder K c₀).toSubalgebra)} = L * Lbar)
    (hn : ordIdeal (intAddMulOrder K c₀) L = n) :
    |(intAddMulOrder K c₀).discr| ≤ 4 * (ℓ : ℤ) ^ n - 1 := by
  let O₀ := intAddMulOrder K c₀
  have hcop' : Nat.Coprime O₀.index ℓ := by
    rw [index_intAddMulOrder, hK]
    simpa using hcop
  have hℓL : (ℓ : O₀.toSubalgebra) ∈ L := by
    rw [← Ideal.span_singleton_le_iff_mem]
    exact hfac.trans_le Ideal.mul_le_left
  have hℓLbar : (ℓ : O₀.toSubalgebra) ∈ Lbar := by
    rw [← Ideal.span_singleton_le_iff_mem]
    exact hfac.trans_le Ideal.mul_le_right
  let IA := toAwayConductorOfNatCastMem hK O₀ hcop' L hℓL
  let IB := toAwayConductorOfNatCastMem hK O₀ hcop' Lbar hℓLbar
  let JA := O₀.integralIdealsAwayConductorEquiv IA
  let JB := O₀.integralIdealsAwayConductorEquiv IB
  have hIA_map :
      (IA : Ideal O₀.toRingOfIntegers).map O₀.toRingOfIntegersEquiv.toRingHom = L :=
    Ideal.map_comap_of_surjective O₀.toRingOfIntegersEquiv.toRingHom
      O₀.toRingOfIntegersEquiv.surjective L
  have hIB_map :
      (IB : Ideal O₀.toRingOfIntegers).map O₀.toRingOfIntegersEquiv.toRingHom = Lbar :=
    Ideal.map_comap_of_surjective O₀.toRingOfIntegersEquiv.toRingHom
      O₀.toRingOfIntegersEquiv.surjective Lbar
  have hJA_ne_JB : (JA : Ideal (𝓞 K)) ≠ (JB : Ideal (𝓞 K)) := by
    intro heq
    have hJAB : JA = JB := Subtype.ext heq
    have hIAB : IA = IB := O₀.integralIdealsAwayConductorEquiv.injective hJAB
    apply hne
    rw [← hIA_map, ← hIB_map, congrArg Subtype.val hIAB]
  have hIA_ne_top : (IA : Ideal O₀.toRingOfIntegers) ≠ ⊤ := by
    intro htop
    apply (inferInstance : L.IsPrime).ne_top
    rw [← hIA_map, htop, Ideal.map_top]
  have hIB_ne_top : (IB : Ideal O₀.toRingOfIntegers) ≠ ⊤ := by
    intro htop
    apply (inferInstance : Lbar.IsPrime).ne_top
    rw [← hIB_map, htop, Ideal.map_top]
  have hJA_ne_top : (JA : Ideal (𝓞 K)) ≠ ⊤ := by
    intro htop
    have h1 : JA = 1 := Subtype.ext (htop.trans Ideal.one_eq_top.symm)
    have hIA1 : IA = 1 := O₀.integralIdealsAwayConductorEquiv.injective
      (h1.trans (map_one O₀.integralIdealsAwayConductorEquiv).symm)
    exact hIA_ne_top ((congrArg Subtype.val hIA1).trans Ideal.one_eq_top)
  have hJB_ne_top : (JB : Ideal (𝓞 K)) ≠ ⊤ := by
    intro htop
    have h1 : JB = 1 := Subtype.ext (htop.trans Ideal.one_eq_top.symm)
    have hIB1 : IB = 1 := O₀.integralIdealsAwayConductorEquiv.injective
      (h1.trans (map_one O₀.integralIdealsAwayConductorEquiv).symm)
    exact hIB_ne_top ((congrArg Subtype.val hIB1).trans Ideal.one_eq_top)
  have hJA_ne_bot : (JA : Ideal (𝓞 K)) ≠ ⊥ :=
    (O₀.mem_integralIdealsPrimeTo_conductorModulus_iff.mp JA.2).1
  have hJB_ne_bot : (JB : Ideal (𝓞 K)) ≠ ⊥ :=
    (O₀.mem_integralIdealsPrimeTo_conductorModulus_iff.mp JB.2).1
  have hIA_mul_IB : (IA : Ideal O₀.toRingOfIntegers) * (IB : Ideal O₀.toRingOfIntegers) =
      Ideal.span {(ℓ : O₀.toRingOfIntegers)} := by
    have hmap_eq : ((IA : Ideal O₀.toRingOfIntegers) * (IB : Ideal O₀.toRingOfIntegers)).map
        O₀.toRingOfIntegersEquiv.toRingHom =
        (Ideal.span {(ℓ : O₀.toRingOfIntegers)}).map O₀.toRingOfIntegersEquiv.toRingHom := by
      rw [Ideal.map_mul, Ideal.map_span, Set.image_singleton, hIA_map, hIB_map]
      simpa using hfac.symm
    have h1 : (((IA : Ideal O₀.toRingOfIntegers) * (IB : Ideal O₀.toRingOfIntegers)).map
        O₀.toRingOfIntegersEquiv.toRingHom).comap O₀.toRingOfIntegersEquiv.toRingHom =
        (IA : Ideal O₀.toRingOfIntegers) * (IB : Ideal O₀.toRingOfIntegers) :=
      Ideal.comap_map_of_bijective O₀.toRingOfIntegersEquiv.toRingHom
        O₀.toRingOfIntegersEquiv.bijective
    have h2 : ((Ideal.span {(ℓ : O₀.toRingOfIntegers)}).map
        O₀.toRingOfIntegersEquiv.toRingHom).comap O₀.toRingOfIntegersEquiv.toRingHom =
        Ideal.span {(ℓ : O₀.toRingOfIntegers)} :=
      Ideal.comap_map_of_bijective O₀.toRingOfIntegersEquiv.toRingHom
        O₀.toRingOfIntegersEquiv.bijective
    rw [← h1, ← h2, hmap_eq]
  have hJA_mul_JB : (JA : Ideal (𝓞 K)) * (JB : Ideal (𝓞 K)) = Ideal.span {(ℓ : 𝓞 K)} := by
    rw [coe_integralIdealsAwayConductorEquiv_apply, coe_integralIdealsAwayConductorEquiv_apply,
      ← Ideal.map_mul, hIA_mul_IB, Ideal.map_span, Set.image_singleton]
    simp
  have hNA_gt1 : 1 < Ideal.absNorm (JA : Ideal (𝓞 K)) := by
    have hne0 : Ideal.absNorm (JA : Ideal (𝓞 K)) ≠ 0 := by
      rwa [ne_eq, Ideal.absNorm_eq_zero_iff]
    have hne1 : Ideal.absNorm (JA : Ideal (𝓞 K)) ≠ 1 := by
      rwa [ne_eq, Ideal.absNorm_eq_one_iff]
    omega
  have hNB_gt1 : 1 < Ideal.absNorm (JB : Ideal (𝓞 K)) := by
    have hne0 : Ideal.absNorm (JB : Ideal (𝓞 K)) ≠ 0 := by
      rwa [ne_eq, Ideal.absNorm_eq_zero_iff]
    have hne1 : Ideal.absNorm (JB : Ideal (𝓞 K)) ≠ 1 := by
      rwa [ne_eq, Ideal.absNorm_eq_one_iff]
    omega
  have hNprod : Ideal.absNorm (JA : Ideal (𝓞 K)) * Ideal.absNorm (JB : Ideal (𝓞 K)) = ℓ ^ 2 := by
    rw [← map_mul Ideal.absNorm, hJA_mul_JB, absNorm_span_natCast_quadratic hK]
  obtain ⟨hNA, hNB⟩ := eq_prime_of_mul_eq_sq hℓ.out hNA_gt1 hNB_gt1 hNprod
  have hJA_max : (JA : Ideal (𝓞 K)).IsMaximal := isMaximal_of_absNorm_prime hℓ.out hNA
  have hJB_max : (JB : Ideal (𝓞 K)).IsMaximal := isMaximal_of_absNorm_prime hℓ.out hNB
  have hJA_prime : (JA : Ideal (𝓞 K)).IsPrime := hJA_max.isPrime
  have hn_pos : 0 < n := by
    rw [← hn, ordIdeal]
    exact orderOf_pos (picClassOfIdeal O₀ L)
  have hpow1 : O₀.picClass (JA ^ n) = 1 := by
    rw [map_pow, ← picClassOfIdeal_eq_picClass hK O₀ hcop' L hℓL, ← hn, ordIdeal]
    exact pow_orderOf_eq_one _
  obtain ⟨β, hβmem, hJAn⟩ := (O₀.picClass_eq_one_iff (JA ^ n)).mp hpow1
  have hJAn_val : (JA : Ideal (𝓞 K)) ^ n = Ideal.span {β} := hJAn
  have hnormβ : Algebra.norm ℤ β = (ℓ : ℤ) ^ n := by
    have h1 : (Algebra.norm ℤ β).natAbs = ℓ ^ n := by
      rw [← Ideal.absNorm_span_singleton, ← hJAn_val, map_pow, hNA]
    have h2 := Int.natAbs_of_nonneg (norm_nonneg_of_isTotallyComplex hK β)
    rw [← h2, h1, Nat.cast_pow]
  have hβ_not_int : (β : K) ∉ Set.range (Int.cast : ℤ → K) := by
    rintro ⟨m, hm⟩
    have hβm : β = (m : 𝓞 K) := RingOfIntegers.coe_injective (by simpa using hm.symm)
    have hm2 : m ^ 2 = (ℓ : ℤ) ^ n := by
      have : Algebra.norm ℤ (m : 𝓞 K) = m ^ 2 := by
        simpa [RingOfIntegers.rank K, hK] using Algebra.norm_algebraMap (S := 𝓞 K) m
      rw [← this, ← hβm, hnormβ]
    have hm2_nat : m.natAbs ^ 2 = ℓ ^ n := by
      have : ((m.natAbs ^ 2 : ℕ) : ℤ) = ((ℓ ^ n : ℕ) : ℤ) := by
        push_cast
        rw [sq_abs, hm2]
      exact_mod_cast this
    obtain ⟨i, _, hi_eq⟩ := (Nat.dvd_prime_pow hℓ.out).mp ⟨m.natAbs, by rw [← hm2_nat]; ring⟩
    have h2i : ℓ ^ (2 * i) = ℓ ^ n := by
      calc ℓ ^ (2 * i) = (ℓ ^ i) ^ 2 := by ring
        _ = m.natAbs ^ 2 := by rw [← hi_eq]
        _ = ℓ ^ n := hm2_nat
    have hn_eq : 2 * i = n := Nat.pow_right_injective hℓ.out.one_lt h2i
    have hi_pos : 0 < i := by omega
    have hspan_m : Ideal.span {β} = Ideal.span {((ℓ ^ i : ℕ) : 𝓞 K)} := by
      rw [hβm]
      have hm_eq : m = ((ℓ ^ i : ℕ) : ℤ) ∨ m = -((ℓ ^ i : ℕ) : ℤ) := by
        rw [← hi_eq]
        exact Int.natAbs_eq m
      rcases hm_eq with rfl | rfl
      · simp
      · rw [Int.cast_neg, Ideal.span_singleton_neg]
        simp
    have hJA_pow_eq : (JA : Ideal (𝓞 K)) ^ (2 * i) =
        (JA : Ideal (𝓞 K)) ^ i * (JB : Ideal (𝓞 K)) ^ i := by
      calc (JA : Ideal (𝓞 K)) ^ (2 * i) = (JA : Ideal (𝓞 K)) ^ n := by rw [hn_eq]
        _ = Ideal.span {β} := hJAn_val
        _ = Ideal.span {((ℓ ^ i : ℕ) : 𝓞 K)} := hspan_m
        _ = (Ideal.span {(ℓ : 𝓞 K)}) ^ i := by
          rw [Ideal.span_singleton_pow, Nat.cast_pow]
        _ = ((JA : Ideal (𝓞 K)) * (JB : Ideal (𝓞 K))) ^ i := by rw [hJA_mul_JB]
        _ = (JA : Ideal (𝓞 K)) ^ i * (JB : Ideal (𝓞 K)) ^ i := mul_pow _ _ _
    have hJAi_ne_bot : (JA : Ideal (𝓞 K)) ^ i ≠ ⊥ := pow_ne_zero i hJA_ne_bot
    have hcancel : (JA : Ideal (𝓞 K)) ^ i = (JB : Ideal (𝓞 K)) ^ i := by
      apply mul_left_cancel₀ hJAi_ne_bot
      rw [← hJA_pow_eq, two_mul, pow_add]
    have hJB_le_JA : (JB : Ideal (𝓞 K)) ≤ (JA : Ideal (𝓞 K)) := by
      intro x hx
      have hpow_mem : x ^ i ∈ (JA : Ideal (𝓞 K)) := by
        rw [← Ideal.span_singleton_le_iff_mem]
        have hxi : Ideal.span {x ^ i} ≤ (JA : Ideal (𝓞 K)) ^ i := by
          rw [Ideal.span_singleton_le_iff_mem, hcancel]
          exact Ideal.pow_mem_pow hx i
        exact hxi.trans (Ideal.pow_le_self hi_pos.ne')
      exact hJA_prime.mem_of_pow_mem i hpow_mem
    exact hJA_ne_JB (hJB_max.eq_of_le hJA_ne_top hJB_le_JA).symm
  have hβ_sub : (β : K) ∈ O₀.toSubalgebra := O₀.mem_toRingOfIntegers.mp hβmem
  have hle_Q := noninteg_norm hK O₀ hβ_sub hβ_not_int
  have hnmQ : Algebra.norm ℚ (β : K) = (ℓ : ℚ) ^ n := by
    rw [← Algebra.coe_norm_int, hnormβ]
    push_cast
    rfl
  rw [hnmQ] at hle_Q
  have hle_Z : |O₀.discr| ≤ 4 * (ℓ : ℤ) ^ n := by
    have : (|O₀.discr| : ℚ) ≤ ((4 * (ℓ : ℤ) ^ n : ℤ) : ℚ) := by
      push_cast
      linarith only [hle_Q]
    exact_mod_cast this
  have hne_Z : |O₀.discr| ≠ 4 * (ℓ : ℤ) ^ n := by
    intro heq
    have hDneg : NumberField.discr K < 0 := discr_neg_of_isTotallyComplex hK
    have hOdiscr : O₀.discr = (c₀ : ℤ) ^ 2 * NumberField.discr K :=
      discr_intAddMulOrder_of_finrank_eq_two hK c₀
    have habs : |O₀.discr| = (c₀ : ℤ) ^ 2 * (-NumberField.discr K) := by
      rw [hOdiscr, abs_mul, abs_sq, abs_of_neg hDneg]
    have hℓ_dvd_prod : (ℓ : ℤ) ∣ (c₀ : ℤ) ^ 2 * (-NumberField.discr K) := by
      rw [← habs, heq]
      refine dvd_mul_of_dvd_right ?_ 4
      exact dvd_pow_self (ℓ : ℤ) hn_pos.ne'
    have hcopZ : IsCoprime (ℓ : ℤ) ((c₀ : ℤ) ^ 2) :=
      (Nat.isCoprime_iff_coprime.mpr hcop.symm).pow_right
    have hℓ_dvd_DK : (ℓ : ℤ) ∣ NumberField.discr K :=
      dvd_neg.mp (hcopZ.dvd_of_dvd_mul_left hℓ_dvd_prod)
    have hram : ℓ ∈ NumberField.ramifiedPrimes K :=
      (NumberField.mem_ramifiedPrimes_iff_dvd_discr hℓ.out).mpr hℓ_dvd_DK
    have hcard1 := NumberField.ncard_primesOver_eq_one_of_mem_ramifiedPrimes hK hram
    have hℓJA : (ℓ : 𝓞 K) ∈ (JA : Ideal (𝓞 K)) := by
      rw [← Ideal.span_singleton_le_iff_mem]
      exact hJA_mul_JB.symm.trans_le Ideal.mul_le_left
    have hℓJB : (ℓ : 𝓞 K) ∈ (JB : Ideal (𝓞 K)) := by
      rw [← Ideal.span_singleton_le_iff_mem]
      exact hJA_mul_JB.symm.trans_le Ideal.mul_le_right
    have hmemA := mem_primesOver_of_natCast_mem hℓ.out hJA_max hℓJA
    have hmemB := mem_primesOver_of_natCast_mem hℓ.out hJB_max hℓJB
    obtain ⟨Q, hQ⟩ := Set.ncard_eq_one.mp hcard1
    have hAQ : (JA : Ideal (𝓞 K)) = Q := by simpa [hQ] using hmemA
    have hBQ : (JB : Ideal (𝓞 K)) = Q := by simpa [hQ] using hmemB
    exact hJA_ne_JB (hAQ.trans hBQ.symm)
  dsimp only [O₀] at hle_Z hne_Z
  omega

/-- **Proposition 2.3(b) (`disc_upper_bound-ramified`, `main.tex:272-281`)**: Let $\mathcal{O}_0$
be the order of conductor $c_0$ coprime to $\ell$ in an imaginary quadratic field $K$. If
$\ell \mathcal{O}_0 = \mathcal{L}^2$ with $\mathcal{L}$ prime and principal, then
$|D_0| \le 4 \ell$ and $D_0 = c_0^2 D_K$ where:
- if $\ell \equiv 1 \pmod 4$, $(D_K, c_0) = (-4\ell, 1)$;
- if $\ell \equiv 3 \pmod 4$, $(D_K, c_0) \in \{(-\ell, 1), (-\ell, 2)\}$;
- if $\ell = 2$, $(D_K, c_0) \in \{(-8, 1), (-4, 1)\}$. -/
theorem disc_upper_bound_ramified {K : Type*} [Field K] [NumberField K] (hK : finrank ℚ K = 2)
    [IsTotallyComplex K] {c₀ ℓ : ℕ} [NeZero c₀] [hℓ : Fact ℓ.Prime] (hcop : Nat.Coprime c₀ ℓ)
    (L : Ideal (intAddMulOrder K c₀).toSubalgebra) [L.IsPrime] [L.IsPrincipal]
    (hfac : Ideal.span {(ℓ : (intAddMulOrder K c₀).toSubalgebra)} = L ^ 2) :
    |(intAddMulOrder K c₀).discr| ≤ 4 * (ℓ : ℤ) ∧
      (intAddMulOrder K c₀).discr = (c₀ : ℤ) ^ 2 * NumberField.discr K ∧
      (ℓ % 4 = 1 → (NumberField.discr K, c₀) = (-4 * (ℓ : ℤ), 1)) ∧
      (ℓ % 4 = 3 →
        (NumberField.discr K, c₀) = (-(ℓ : ℤ), 1) ∨
          (NumberField.discr K, c₀) = (-(ℓ : ℤ), 2)) ∧
      (ℓ = 2 →
        (NumberField.discr K, c₀) = (-8, 1) ∨
          (NumberField.discr K, c₀) = (-4, 1)) := by
  let O₀ := intAddMulOrder K c₀
  have hcop' : Nat.Coprime O₀.index ℓ := by
    rw [index_intAddMulOrder, hK]
    simpa using hcop
  have hℓL : (ℓ : O₀.toSubalgebra) ∈ L := by
    rw [← Ideal.span_singleton_le_iff_mem]
    exact hfac.trans_le (Ideal.pow_le_self (by decide : 2 ≠ 0))
  let IA := toAwayConductorOfNatCastMem hK O₀ hcop' L hℓL
  let JA := O₀.integralIdealsAwayConductorEquiv IA
  have hIA_map :
      (IA : Ideal O₀.toRingOfIntegers).map O₀.toRingOfIntegersEquiv.toRingHom = L :=
    Ideal.map_comap_of_surjective O₀.toRingOfIntegersEquiv.toRingHom
      O₀.toRingOfIntegersEquiv.surjective L
  have hIA_sq : (IA : Ideal O₀.toRingOfIntegers) ^ 2 =
      Ideal.span {(ℓ : O₀.toRingOfIntegers)} := by
    rw [sq]
    have hmap_eq : ((IA : Ideal O₀.toRingOfIntegers) * (IA : Ideal O₀.toRingOfIntegers)).map
        O₀.toRingOfIntegersEquiv.toRingHom =
        (Ideal.span {(ℓ : O₀.toRingOfIntegers)}).map O₀.toRingOfIntegersEquiv.toRingHom := by
      rw [Ideal.map_mul, Ideal.map_span, Set.image_singleton, hIA_map, ← sq]
      simpa using hfac.symm
    have h1 : (((IA : Ideal O₀.toRingOfIntegers) * (IA : Ideal O₀.toRingOfIntegers)).map
        O₀.toRingOfIntegersEquiv.toRingHom).comap O₀.toRingOfIntegersEquiv.toRingHom =
        (IA : Ideal O₀.toRingOfIntegers) * (IA : Ideal O₀.toRingOfIntegers) :=
      Ideal.comap_map_of_bijective O₀.toRingOfIntegersEquiv.toRingHom
        O₀.toRingOfIntegersEquiv.bijective
    have h2 : ((Ideal.span {(ℓ : O₀.toRingOfIntegers)}).map
        O₀.toRingOfIntegersEquiv.toRingHom).comap O₀.toRingOfIntegersEquiv.toRingHom =
        Ideal.span {(ℓ : O₀.toRingOfIntegers)} :=
      Ideal.comap_map_of_bijective O₀.toRingOfIntegersEquiv.toRingHom
        O₀.toRingOfIntegersEquiv.bijective
    rw [← h1, ← h2, hmap_eq]
  have hJA_sq : (JA : Ideal (𝓞 K)) ^ 2 = Ideal.span {(ℓ : 𝓞 K)} := by
    rw [sq, coe_integralIdealsAwayConductorEquiv_apply, ← Ideal.map_mul, ← sq, hIA_sq,
      Ideal.map_span, Set.image_singleton]
    simp
  have hIA_ne_top : (IA : Ideal O₀.toRingOfIntegers) ≠ ⊤ := by
    intro htop
    apply (inferInstance : L.IsPrime).ne_top
    rw [← hIA_map, htop, Ideal.map_top]
  have hJA_ne_top : (JA : Ideal (𝓞 K)) ≠ ⊤ := by
    intro htop
    have h1 : JA = 1 := Subtype.ext (htop.trans Ideal.one_eq_top.symm)
    have hIA1 : IA = 1 := O₀.integralIdealsAwayConductorEquiv.injective
      (h1.trans (map_one O₀.integralIdealsAwayConductorEquiv).symm)
    exact hIA_ne_top ((congrArg Subtype.val hIA1).trans Ideal.one_eq_top)
  have hJA_ne_bot : (JA : Ideal (𝓞 K)) ≠ ⊥ :=
    (O₀.mem_integralIdealsPrimeTo_conductorModulus_iff.mp JA.2).1
  have hNA_gt1 : 1 < Ideal.absNorm (JA : Ideal (𝓞 K)) := by
    have hne0 : Ideal.absNorm (JA : Ideal (𝓞 K)) ≠ 0 := by
      rwa [ne_eq, Ideal.absNorm_eq_zero_iff]
    have hne1 : Ideal.absNorm (JA : Ideal (𝓞 K)) ≠ 1 := by
      rwa [ne_eq, Ideal.absNorm_eq_one_iff]
    omega
  have hNsq : Ideal.absNorm (JA : Ideal (𝓞 K)) * Ideal.absNorm (JA : Ideal (𝓞 K)) = ℓ ^ 2 := by
    rw [← map_mul Ideal.absNorm, ← sq, hJA_sq, absNorm_span_natCast_quadratic hK]
  have hNA : Ideal.absNorm (JA : Ideal (𝓞 K)) = ℓ :=
    (eq_prime_of_mul_eq_sq hℓ.out hNA_gt1 hNA_gt1 hNsq).1
  have hJA_max : (JA : Ideal (𝓞 K)).IsMaximal := isMaximal_of_absNorm_prime hℓ.out hNA
  have hpic1 : O₀.picClass JA = 1 := by
    rw [← picClassOfIdeal_eq_picClass hK O₀ hcop' L hℓL,
      picClassOfIdeal_of_isUnit O₀ L (isUnit_coeIdeal_of_prime_over_coprime hK O₀ hcop' L hℓL),
      ClassGroup.mk_eq_one_iff]
    rcases (inferInstance : L.IsPrincipal).principal with ⟨g, hg⟩
    refine ⟨(g : K), ?_⟩
    dsimp only [O₀]
    rw [IsUnit.unit_spec, hg]
    ext z
    simp only [FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.mem_coeIdeal,
      Submodule.mem_span_singleton, smul_eq_mul, Subalgebra.smul_def, Subalgebra.algebraMap_eq]
    exact ⟨fun ⟨_, ⟨r, rfl⟩, hz⟩ ↦ ⟨r, by simpa using hz⟩,
      fun ⟨r, hr⟩ ↦ ⟨r * g, ⟨r, rfl⟩, by simpa using hr⟩⟩
  obtain ⟨β, hβmem, hJA_span⟩ := (O₀.picClass_eq_one_iff JA).mp hpic1
  have hnormβ : Algebra.norm ℤ β = (ℓ : ℤ) := by
    have h1 : (Algebra.norm ℤ β).natAbs = ℓ := by
      rw [← Ideal.absNorm_span_singleton, ← hJA_span, hNA]
    have h2 := Int.natAbs_of_nonneg (norm_nonneg_of_isTotallyComplex hK β)
    rw [← h2, h1]
  have hβ_not_int : (β : K) ∉ Set.range (Int.cast : ℤ → K) := by
    rintro ⟨m, hm⟩
    have hβm : β = (m : 𝓞 K) := RingOfIntegers.coe_injective (by simpa using hm.symm)
    have hm2 : m ^ 2 = (ℓ : ℤ) := by
      have : Algebra.norm ℤ (m : 𝓞 K) = m ^ 2 := by
        simpa [RingOfIntegers.rank K, hK] using Algebra.norm_algebraMap (S := 𝓞 K) m
      rw [← this, ← hβm, hnormβ]
    have hsq : IsSquare ℓ := ⟨m.natAbs, by
      have : ((ℓ : ℕ) : ℤ) = ((m.natAbs * m.natAbs : ℕ) : ℤ) := by
        push_cast
        rw [← sq, sq_abs, hm2]
      exact_mod_cast this⟩
    exact hℓ.out.not_isSquare hsq
  have hβ_sub : (β : K) ∈ O₀.toSubalgebra := O₀.mem_toRingOfIntegers.mp hβmem
  have hnmQ : Algebra.norm ℚ (β : K) = (ℓ : ℚ) := by
    rw [← Algebra.coe_norm_int, hnormβ]
    push_cast
    rfl
  have hle_Q := noninteg_norm hK O₀ hβ_sub hβ_not_int
  rw [hnmQ] at hle_Q
  have hD0_le : |O₀.discr| ≤ 4 * (ℓ : ℤ) := by
    have : (|O₀.discr| : ℚ) ≤ ((4 * (ℓ : ℤ) : ℤ) : ℚ) := by
      push_cast
      linarith only [hle_Q]
    exact_mod_cast this
  have hOdiscr : O₀.discr = (c₀ : ℤ) ^ 2 * NumberField.discr K :=
    discr_intAddMulOrder_of_finrank_eq_two hK c₀
  have hℓJA : (ℓ : 𝓞 K) ∈ (JA : Ideal (𝓞 K)) := by
    rw [← Ideal.span_singleton_le_iff_mem]
    exact hJA_sq.symm.trans_le (Ideal.pow_le_self (by decide : 2 ≠ 0))
  have hmemA := mem_primesOver_of_natCast_mem hℓ.out hJA_max hℓJA
  have hP_ne_bot : (Ideal.span {(ℓ : ℤ)} : Ideal ℤ) ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact Int.natCast_ne_zero.mpr hℓ.out.ne_zero
  have hmap_eq : (Ideal.span {(ℓ : ℤ)} : Ideal ℤ).map (algebraMap ℤ (𝓞 K)) =
      Ideal.span {(ℓ : 𝓞 K)} := by
    rw [Ideal.map_span, Set.image_singleton]
    simp
  have hram : ℓ ∈ NumberField.ramifiedPrimes K := by
    have : (JA : Ideal (𝓞 K)).IsPrime := hJA_max.isPrime
    have : (JA : Ideal (𝓞 K)).LiesOver (Ideal.span {(ℓ : ℤ)} : Ideal ℤ) := hmemA.2
    have hmap_le_JA : (Ideal.span {(ℓ : ℤ)} : Ideal ℤ).map (algebraMap ℤ (𝓞 K)) ≤
        (JA : Ideal (𝓞 K)) := by
      rw [hmap_eq, Ideal.span_singleton_le_iff_mem]
      exact hℓJA
    have hne1' : (Ideal.span {(ℓ : ℤ)} : Ideal ℤ).ramificationIdx' (JA : Ideal (𝓞 K)) ≠ 1 :=
      (Ideal.ramificationIdx'_ne_one_iff hmap_le_JA).mpr (by rw [hmap_eq, hJA_sq])
    rw [Ideal.ramificationIdx'_eq_ramificationIdx _ _ hP_ne_bot] at hne1'
    rw [NumberField.mem_ramifiedPrimes_iff,
      Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
    exact ⟨hℓ.out, fun hall ↦ hne1' (hall (JA : Ideal (𝓞 K)) hmemA.2)⟩
  have hℓ_dvd_DK : (ℓ : ℤ) ∣ NumberField.discr K :=
    (NumberField.mem_ramifiedPrimes_iff_dvd_discr hℓ.out).mp hram
  have hDneg : NumberField.discr K < 0 := discr_neg_of_isTotallyComplex hK
  have hfund : (NumberField.discr K).IsFundamentalDiscr := isFundamentalDiscr_discr hK
  have hc0_pos : 0 < c₀ := Nat.pos_of_ne_zero (NeZero.ne c₀)
  have habs : |O₀.discr| = (c₀ : ℤ) ^ 2 * (-NumberField.discr K) := by
    rw [hOdiscr, abs_mul, abs_sq, abs_of_neg hDneg]
  rcases dvd_neg.mpr hℓ_dvd_DK with ⟨k, hk⟩
  have hk_pos : 0 < k := by
    have hℓ_pos : (0 : ℤ) < ℓ := by exact_mod_cast hℓ.out.pos
    nlinarith only [hℓ_pos, hDneg, hk]
  have hc0k_le : (c₀ : ℤ) ^ 2 * k ≤ 4 := by
    have hℓ_pos : (0 : ℤ) < ℓ := by exact_mod_cast hℓ.out.pos
    have hmul_le : (c₀ : ℤ) ^ 2 * ((ℓ : ℤ) * k) ≤ 4 * (ℓ : ℤ) := by
      rw [← hk, ← habs]
      exact hD0_le
    nlinarith only [hℓ_pos, hmul_le]
  have hc0_sq_le : (c₀ : ℤ) ^ 2 ≤ 4 := by nlinarith only [hk_pos, hc0k_le]
  have hc0_le2 : c₀ ≤ 2 := by
    by_contra hgt
    have h3 : (3 : ℤ) ≤ c₀ := by
      have : 3 ≤ c₀ := by omega
      exact_mod_cast this
    nlinarith only [h3, hc0_sq_le]
  have hk_le4 : k ≤ 4 := by
    have hc1 : (1 : ℤ) ≤ (c₀ : ℤ) ^ 2 := by
      have hc0Z : (1 : ℤ) ≤ c₀ := by exact_mod_cast hc0_pos
      nlinarith only [hc0Z]
    nlinarith only [hc1, hc0k_le]
  have hc0_cases : c₀ = 1 ∨ c₀ = 2 := by omega
  have hDK_eq : NumberField.discr K = -(k * (ℓ : ℤ)) := by linarith only [hk]
  refine ⟨hD0_le, hOdiscr, ?_, ?_, ?_⟩
  · intro hℓ4
    have hℓZ4 : (ℓ : ℤ) % 4 = 1 := by exact_mod_cast hℓ4
    have hmod := hfund.emod_four_eq_zero_or_one
    interval_cases k
    · exfalso
      rw [hDK_eq] at hmod
      omega
    · exfalso
      rw [hDK_eq] at hmod
      omega
    · exfalso
      have hc0_1 : c₀ = 1 := by
        rcases hc0_cases with h1 | h2
        · exact h1
        · exfalso; rw [h2] at hc0k_le; norm_num at hc0k_le
      obtain ⟨b, hb, htr_eq⟩ := exists_four_mul_norm_eq_trace_sq_add_mul_abs_discr hK O₀ hβ_sub
        hβ_not_int
      obtain ⟨tZ, htZ⟩ : ∃ tZ : ℤ, (tZ : ℚ) = Algebra.trace ℚ K (β : K) :=
        ⟨Algebra.trace ℤ (𝓞 K) β, Algebra.coe_trace_int β⟩
      rw [hnmQ, ← htZ, habs, hc0_1, hDK_eq] at htr_eq
      have hZ : 4 * (ℓ : ℤ) = tZ ^ 2 + b ^ 2 * (3 * (ℓ : ℤ)) := by
        have hQ : ((4 * (ℓ : ℤ) : ℤ) : ℚ) =
            ((tZ ^ 2 + b ^ 2 * (3 * (ℓ : ℤ)) : ℤ) : ℚ) := by
          push_cast
          simpa using htr_eq
        exact_mod_cast hQ
      have hb2_pos : 0 < b ^ 2 := sq_pos_of_ne_zero hb
      have hb2_eq1 : b ^ 2 = 1 := by
        have hℓ_pos : (0 : ℤ) < ℓ := by exact_mod_cast hℓ.out.pos
        have ht2 : 0 ≤ tZ ^ 2 := sq_nonneg tZ
        nlinarith only [hℓ_pos, ht2, hb2_pos, hZ]
      have ht2_eq : tZ ^ 2 = (ℓ : ℤ) := by
        rw [hb2_eq1] at hZ
        linarith only [hZ]
      have hsq : IsSquare ℓ := ⟨tZ.natAbs, by
        have : ((ℓ : ℕ) : ℤ) = ((tZ.natAbs * tZ.natAbs : ℕ) : ℤ) := by
          push_cast
          rw [← sq, sq_abs, ht2_eq]
        exact_mod_cast this⟩
      exact hℓ.out.not_isSquare hsq
    · have hc0_1 : c₀ = 1 := by
        rcases hc0_cases with h1 | h2
        · exact h1
        · exfalso; rw [h2] at hc0k_le; norm_num at hc0k_le
      have hDK_val : NumberField.discr K = -4 * (ℓ : ℤ) := by linarith only [hDK_eq]
      rw [hDK_val, hc0_1]
  · intro hℓ4
    have hℓZ4 : (ℓ : ℤ) % 4 = 3 := by exact_mod_cast hℓ4
    have hmod := hfund.emod_four_eq_zero_or_one
    interval_cases k
    · have hDK_val : NumberField.discr K = -(ℓ : ℤ) := by linarith only [hDK_eq]
      rcases hc0_cases with h1 | h2
      · left; rw [hDK_val, h1]
      · right; rw [hDK_val, h2]
    · exfalso
      rw [hDK_eq] at hmod
      omega
    · exfalso
      rw [hDK_eq] at hmod
      omega
    · exfalso
      rcases Int.isFundamentalDiscr_iff_squarefree.mp hfund with ⟨h1, _⟩ | ⟨_, _, hm4⟩
      · rw [hDK_eq] at h1
        omega
      · rw [hDK_eq] at hm4
        have hdiv : -(4 * (ℓ : ℤ)) / 4 = -(ℓ : ℤ) := by
          have hrew : -(4 * (ℓ : ℤ)) = 4 * (-(ℓ : ℤ)) := by ring
          rw [hrew, Int.mul_ediv_cancel_left _ (by decide)]
        rw [hdiv] at hm4
        omega
  · intro hℓ2
    have hDK2 : NumberField.discr K = -(k * 2) := by
      rw [hDK_eq, hℓ2]
      norm_num
    interval_cases k
    · exfalso
      have : ¬ (-2 : ℤ).IsFundamentalDiscr := by decide
      exact this (by simpa [hDK2] using hfund)
    · have hc0_1 : c₀ = 1 := by
        rcases hc0_cases with h1 | h2
        · exact h1
        · exfalso
          rw [hℓ2, h2] at hcop
          exact (by decide : ¬ Nat.Coprime 2 2) hcop
      have hDK_val : NumberField.discr K = -4 := by linarith only [hDK2]
      right
      rw [hDK_val, hc0_1]
    · exfalso
      have : ¬ (-6 : ℤ).IsFundamentalDiscr := by decide
      exact this (by simpa [hDK2] using hfund)
    · have hc0_1 : c₀ = 1 := by
        rcases hc0_cases with h1 | h2
        · exact h1
        · exfalso; rw [h2] at hc0k_le; norm_num at hc0k_le
      have hDK_val : NumberField.discr K = -8 := by linarith only [hDK2]
      left
      rw [hDK_val, hc0_1]

/-! ### Appendix A, Lemma A.2 (`order_mod_integer`) -/

/-- **Lemma A.2 (`order_mod_integer`, `main.tex:1648-1652`)**: Given that
$\mathcal{O}_m = \mathbb{Z} + m \mathcal{O}_K$ has conductor $m$ coprime to $n$, the inclusion
$\mathcal{O}_m \hookrightarrow \mathcal{O}_K$ induces a ring isomorphism
$\mathcal{O}_m / n \mathcal{O}_m \simeq \mathcal{O}_K / n \mathcal{O}_K$. -/
@[expose]
def order_mod_integer_ringEquiv (K : Type*) [Field K] [NumberField K] (m n : ℕ) [NeZero m]
    (hcop : Nat.Coprime m n) :
    ((intAddMulOrder K m).toRingOfIntegers ⧸
        Ideal.span {(n : (intAddMulOrder K m).toRingOfIntegers)}) ≃+*
      (𝓞 K ⧸ Ideal.span {(n : 𝓞 K)}) := by
  let Om := (intAddMulOrder K m).toRingOfIntegers
  let Jm : Ideal Om := Ideal.span {(n : Om)}
  let JK : Ideal (𝓞 K) := Ideal.span {(n : 𝓞 K)}
  let φ : Om →+* (𝓞 K ⧸ JK) := (Ideal.Quotient.mk JK).comp (Om.val : Om →+* 𝓞 K)
  have hbez := Nat.gcd_eq_gcd_ab m n
  rw [hcop] at hbez
  set u : ℤ := Nat.gcdA m n
  set v : ℤ := Nat.gcdB m n
  have huv : (m : ℤ) * u + (n : ℤ) * v = 1 := by simpa [u, v] using hbez.symm
  have huvK : (m : 𝓞 K) * (u : 𝓞 K) + (n : 𝓞 K) * (v : 𝓞 K) = 1 := by
    have hcast : (((m : ℤ) * u + (n : ℤ) * v : ℤ) : 𝓞 K) = (1 : 𝓞 K) := by
      rw [huv, Int.cast_one]
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast] using hcast
  have hsurj : Function.Surjective φ := by
    intro q
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hmem : ((m : 𝓞 K) * ((u : 𝓞 K) * z)) ∈ Om := by
      rw [mem_toRingOfIntegers_intAddMulOrder]
      exact ⟨0, (u : 𝓞 K) * z, by simp⟩
    refine ⟨⟨(m : 𝓞 K) * ((u : 𝓞 K) * z), hmem⟩, ?_⟩
    change Ideal.Quotient.mk JK ((m : 𝓞 K) * ((u : 𝓞 K) * z)) = Ideal.Quotient.mk JK z
    rw [Ideal.Quotient.eq]
    refine Ideal.mem_span_singleton.mpr ⟨-(v : 𝓞 K) * z, ?_⟩
    linear_combination z * huvK
  have hker : RingHom.ker φ = Jm := by
    ext x
    rw [RingHom.mem_ker]
    change Ideal.Quotient.mk JK (x : 𝓞 K) = 0 ↔ x ∈ Jm
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
    refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun ⟨w, hw⟩ ↦ ⟨(w : 𝓞 K), by simpa using congrArg Subtype.val hw⟩⟩
    have hw_eq : w = (m : 𝓞 K) * ((u : 𝓞 K) * w) + (v : 𝓞 K) * (x : 𝓞 K) := by
      linear_combination -w * huvK - (v : 𝓞 K) * hw
    have hw_mem : w ∈ Om := by
      rw [hw_eq]
      refine add_mem ?_ (mul_mem (Om.intCast_mem v) x.2)
      rw [mem_toRingOfIntegers_intAddMulOrder]
      exact ⟨0, (u : 𝓞 K) * w, by simp⟩
    exact ⟨⟨w, hw_mem⟩, Subtype.ext (by simpa using hw)⟩
  exact (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)

/-- Evaluation of `order_mod_integer_ringEquiv` on cosets: induced by the inclusion
$\mathcal{O}_m \hookrightarrow \mathcal{O}_K$. -/
@[simp]
theorem order_mod_integer_ringEquiv_mk (K : Type*) [Field K] [NumberField K] (m n : ℕ) [NeZero m]
    (hcop : Nat.Coprime m n) (x : (intAddMulOrder K m).toRingOfIntegers) :
    order_mod_integer_ringEquiv K m n hcop
      (Ideal.Quotient.mk (Ideal.span {(n : (intAddMulOrder K m).toRingOfIntegers)}) x) =
      Ideal.Quotient.mk (Ideal.span {(n : 𝓞 K)}) (x : 𝓞 K) :=
  rfl

/-- **Lemma A.2 (`order_mod_integer`, `main.tex:1653`)**: Unit-group isomorphism
$(\mathcal{O}_m / n \mathcal{O}_m)^\times \simeq (\mathcal{O}_K / n \mathcal{O}_K)^\times$ when
$\gcd(m, n) = 1$. -/
def order_mod_integer_unitsEquiv (K : Type*) [Field K] [NumberField K] (m n : ℕ) [NeZero m]
    (hcop : Nat.Coprime m n) :
    ((intAddMulOrder K m).toRingOfIntegers ⧸
        Ideal.span {(n : (intAddMulOrder K m).toRingOfIntegers)})ˣ ≃*
      (𝓞 K ⧸ Ideal.span {(n : 𝓞 K)})ˣ :=
  Units.mapEquiv (order_mod_integer_ringEquiv K m n hcop).toMulEquiv

/-! ### Appendix B, Lemma B.1 (`inject_Z_to_OK`) & Corollary B.2 (`inject_Z_to_OK_gps`) -/

/-- Exact intersection identity
$\mathcal{L}^d \cap \mathbb{Z} = \ell^{\lceil d / e \rceil}\mathbb{Z}$ (`main.tex:1708`) for a
prime ideal $\mathcal{L}$ of $\mathcal{O}_K$ lying over a rational prime $\ell$ with ramification
index $e = e(\mathcal{L} \mid \ell)$. -/
theorem intCast_mem_pow_prime_over_iff {K : Type*} [Field K] [NumberField K]
    (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (L : Ideal (𝓞 K)) [L.IsPrime]
    [L.LiesOver (Ideal.span {(ℓ : ℤ)} : Ideal ℤ)] (d : ℕ) (m : ℤ) :
    (m : 𝓞 K) ∈ L ^ d ↔
      ((ℓ ^ ((d + L.ramificationIdx ℤ - 1) / L.ramificationIdx ℤ) : ℕ) : ℤ) ∣ m := by
  set e := L.ramificationIdx ℤ
  have hP_ne_bot : (Ideal.span {(ℓ : ℤ)} : Ideal ℤ) ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact Int.natCast_ne_zero.mpr hℓ.out.ne_zero
  have hL_ne_bot : L ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hP_ne_bot L
  have he_pos : 0 < e := Ideal.ramificationIdx_pos ℤ L
  have he_eq' : (Ideal.span {(ℓ : ℤ)} : Ideal ℤ).ramificationIdx' L = e :=
    Ideal.ramificationIdx'_eq_ramificationIdx _ L hP_ne_bot
  by_cases hm0 : m = 0
  · subst hm0
    simp
  · by_cases hd0 : d = 0
    · subst hd0
      have hdiv0 : (0 + e - 1) / e = 0 := Nat.div_eq_of_lt (by omega)
      rw [hdiv0]
      simp
    · set k := m.natAbs.factorization ℓ
      have hm_ne_nat : m.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hm0
      have hk_dvd : ℓ ^ k ∣ m.natAbs := Nat.ordProj_dvd m.natAbs ℓ
      obtain ⟨u_nat, hu_nat⟩ := hk_dvd
      have hu_not_dvd : ¬ ℓ ∣ u_nat := by
        intro hdvd
        have hpow_dvd : ℓ ^ (k + 1) ∣ m.natAbs := by
          rcases hdvd with ⟨w, rfl⟩
          exact ⟨w, by rw [hu_nat]; ring⟩
        have hle : k + 1 ≤ m.natAbs.factorization ℓ :=
          (hℓ.out.pow_dvd_iff_le_factorization hm_ne_nat).mp hpow_dvd
        omega
      have hm_abs : m = ((ℓ ^ k * u_nat : ℕ) : ℤ) ∨ m = -((ℓ ^ k * u_nat : ℕ) : ℤ) :=
        hu_nat ▸ Int.natAbs_eq m
      have hspan_m : Ideal.span {(m : 𝓞 K)} =
          (Ideal.span {(ℓ : 𝓞 K)}) ^ k * Ideal.span {(u_nat : 𝓞 K)} := by
        rcases hm_abs with hm_eq | hm_eq
        · rw [hm_eq]
          push_cast
          rw [← Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_pow]
        · rw [hm_eq, Int.cast_neg, Ideal.span_singleton_neg]
          push_cast
          rw [← Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_pow]
      have hu_not_mem_L : (u_nat : 𝓞 K) ∉ L := by
        intro huL
        have hcomap : L.comap (algebraMap ℤ (𝓞 K)) = Ideal.span {(ℓ : ℤ)} :=
          ((inferInstance : L.LiesOver (Ideal.span {(ℓ : ℤ)} : Ideal ℤ)).over).symm
        have huZ : (u_nat : ℤ) ∈ Ideal.span {(ℓ : ℤ)} := by
          rw [← hcomap, Ideal.mem_comap]
          simpa using huL
        rw [Ideal.mem_span_singleton] at huZ
        exact hu_not_dvd (Int.natCast_dvd_natCast.mp huZ)
      have hL_max : L.IsMaximal := (inferInstance : L.IsPrime).isMaximal hL_ne_bot
      have hcop_Lu : IsCoprime L (Ideal.span {(u_nat : 𝓞 K)}) := by
        rw [Ideal.isCoprime_iff_sup_eq]
        by_contra hne_top
        have hle_L : L ⊔ Ideal.span {(u_nat : 𝓞 K)} = L :=
          (hL_max.eq_of_le hne_top le_sup_left).symm
        have : (u_nat : 𝓞 K) ∈ L :=
          hle_L ▸ Submodule.mem_sup_right (Ideal.subset_span (Set.mem_singleton _))
        exact hu_not_mem_L this
      have hmap_ℓ : (Ideal.span {(ℓ : ℤ)} : Ideal ℤ).map (algebraMap ℤ (𝓞 K)) =
          Ideal.span {(ℓ : 𝓞 K)} := by
        rw [Ideal.map_span, Set.image_singleton]
        simp
      have hL_pow_dvd_ℓ : L ^ e ∣ Ideal.span {(ℓ : 𝓞 K)} := by
        rw [← hmap_ℓ, Ideal.dvd_iff_le, ← he_eq']
        exact Ideal.le_pow_ramificationIdx'
      obtain ⟨R, hR_eq⟩ := hL_pow_dvd_ℓ
      have hL_not_dvd_R : ¬ (L ∣ R) := by
        intro ⟨R', hR'⟩
        have hle_succ : (Ideal.span {(ℓ : ℤ)} : Ideal ℤ).map (algebraMap ℤ (𝓞 K)) ≤
            L ^ (e + 1) := by
          rw [hmap_ℓ, ← Ideal.dvd_iff_le]
          exact ⟨R', by rw [hR_eq, hR', pow_succ, mul_assoc]⟩
        -- Bounding the exponent via `absNorm`:
        have hNL_gt1 : 1 < Ideal.absNorm L := by
          have hne0 : Ideal.absNorm L ≠ 0 := by rwa [ne_eq, Ideal.absNorm_eq_zero_iff]
          have hne1 : Ideal.absNorm L ≠ 1 := by
            rw [ne_eq, Ideal.absNorm_eq_one_iff]
            exact hL_max.ne_top
          omega
        have hN_ℓ_ne0 : Ideal.absNorm (Ideal.span {(ℓ : 𝓞 K)}) ≠ 0 := by
          rw [ne_eq, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
          exact Nat.cast_ne_zero.mpr hℓ.out.ne_zero
        have hbound : ∃ B : ℕ, ∀ j : ℕ,
            (Ideal.span {(ℓ : ℤ)} : Ideal ℤ).map (algebraMap ℤ (𝓞 K)) ≤ L ^ j → j ≤ B := by
          refine ⟨Ideal.absNorm (Ideal.span {(ℓ : 𝓞 K)}), fun j hj ↦ ?_⟩
          rw [hmap_ℓ, ← Ideal.dvd_iff_le] at hj
          rcases hj with ⟨C, hC⟩
          have hN_eq : Ideal.absNorm (Ideal.span {(ℓ : 𝓞 K)}) = (Ideal.absNorm L) ^ j *
              Ideal.absNorm C := by
            rw [hC, map_mul, map_pow]
          have hN_pos : 0 < Ideal.absNorm (Ideal.span {(ℓ : 𝓞 K)}) := Nat.pos_of_ne_zero hN_ℓ_ne0
          have hpow_le : (Ideal.absNorm L) ^ j ≤ Ideal.absNorm (Ideal.span {(ℓ : 𝓞 K)}) :=
            Nat.le_of_dvd hN_pos ⟨Ideal.absNorm C, hN_eq⟩
          exact le_trans (Nat.lt_pow_self hNL_gt1).le hpow_le
        classical
        have hfind := he_eq'.symm.trans (Ideal.ramificationIdx'_eq_find hbound)
        have hspec := Nat.find_spec hbound (e + 1) hle_succ
        omega
      have hcop_LR : IsCoprime L R := by
        rw [Ideal.isCoprime_iff_sup_eq]
        by_contra hne_top
        have hle_L : L ⊔ R = L := (hL_max.eq_of_le hne_top le_sup_left).symm
        have hRL : R ≤ L := le_sup_right.trans_eq hle_L
        exact hL_not_dvd_R (Ideal.dvd_iff_le.mpr hRL)
      have hmem_iff_dvd : (m : 𝓞 K) ∈ L ^ d ↔ L ^ d ∣ Ideal.span {(m : 𝓞 K)} := by
        rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
      rw [hmem_iff_dvd, hspan_m, hR_eq, mul_pow, ← pow_mul, mul_assoc]
      have hcop_Rk_u : IsCoprime L (R ^ k * Ideal.span {(u_nat : 𝓞 K)}) :=
        (hcop_LR.pow_right).mul_right hcop_Lu
      have hcop_Ld : IsCoprime (L ^ d) (R ^ k * Ideal.span {(u_nat : 𝓞 K)}) := hcop_Rk_u.pow_left
      have hdvd_Lpow : L ^ d ∣ L ^ (e * k) * (R ^ k * Ideal.span {(u_nat : 𝓞 K)}) ↔
          L ^ d ∣ L ^ (e * k) :=
        ⟨hcop_Ld.dvd_of_dvd_mul_right, fun h ↦ dvd_mul_of_dvd_left h _⟩
      rw [hdvd_Lpow]
      have hpow_iff : L ^ d ∣ L ^ (e * k) ↔ d ≤ e * k := by
        refine ⟨fun hdvd ↦ ?_, fun hle ↦ pow_dvd_pow L hle⟩
        by_contra hgt
        obtain ⟨C, hC⟩ := hdvd
        have hsplit : d = e * k + (d - e * k) := by omega
        have hpos_diff : 0 < d - e * k := by omega
        have hLek_ne_bot : L ^ (e * k) ≠ ⊥ := pow_ne_zero (e * k) hL_ne_bot
        have h1 : L ^ (e * k) * (1 : Ideal (𝓞 K)) = L ^ (e * k) * (L ^ (d - e * k) * C) := by
          rw [mul_one, ← mul_assoc, ← pow_add, ← hsplit, ← hC]
        have htop_eq := mul_left_cancel₀ hLek_ne_bot h1
        have htop_le : (⊤ : Ideal (𝓞 K)) ≤ L := by
          rw [← Ideal.one_eq_top, htop_eq]
          exact Ideal.mul_le_left.trans (Ideal.pow_le_self hpos_diff.ne')
        exact hL_max.ne_top (top_unique htop_le)
      rw [hpow_iff]
      have hceil_iff : d ≤ e * k ↔ (d + e - 1) / e ≤ k := by
        rw [← Nat.lt_succ_iff (m := (d + e - 1) / e), Nat.div_lt_iff_lt_mul he_pos]
        have : k.succ * e = e * k + e := by rw [Nat.succ_eq_add_one]; ring
        omega
      rw [hceil_iff]
      set c := (d + e - 1) / e
      have hdvd_int_iff : ((ℓ ^ c : ℕ) : ℤ) ∣ m ↔ ℓ ^ c ∣ m.natAbs := by
        rw [← Int.natCast_dvd]
      rw [hdvd_int_iff, hℓ.out.pow_dvd_iff_le_factorization hm_ne_nat]

/-- Canonical ring homomorphism
$\mathbb{Z}/\ell^{\lceil d/e \rceil}\mathbb{Z} \to \mathcal{O}_K / \mathcal{L}^d$ of Lemma B.1. -/
def zmodToQuotientPrimePow {K : Type*} [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime]
    (L : Ideal (𝓞 K)) [L.IsPrime] [L.LiesOver (Ideal.span {(ℓ : ℤ)} : Ideal ℤ)] (d : ℕ) :
    ZMod (ℓ ^ ((d + L.ramificationIdx ℤ - 1) / L.ramificationIdx ℤ)) →+* (𝓞 K ⧸ L ^ d) :=
  let N := ℓ ^ ((d + L.ramificationIdx ℤ - 1) / L.ramificationIdx ℤ)
  (Ideal.Quotient.lift (Ideal.span {(N : ℤ)}) (Int.castRingHom (𝓞 K ⧸ L ^ d)) fun m hm ↦ by
    rw [eq_intCast, ← map_intCast (Ideal.Quotient.mk (L ^ d)), Ideal.Quotient.eq_zero_iff_mem,
      intCast_mem_pow_prime_over_iff ℓ L d m]
    exact Ideal.mem_span_singleton.mp hm).comp
    (Int.quotientSpanNatEquivZMod N).symm.toRingHom

/-- **Lemma B.1 (`inject_Z_to_OK`, `main.tex:1694-1703`, part 1)**: For $d \ge 1$ and a prime ideal
$\mathcal{L}$ of $\mathcal{O}_K$ above the prime $\ell$ with ramification index $e$, the induced
ring homomorphism $\mathbb{Z}/\ell^{\lceil d/e \rceil}\mathbb{Z} \to \mathcal{O}_K / \mathcal{L}^d$
is injective. -/
theorem inject_Z_to_OK {K : Type*} [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime]
    (L : Ideal (𝓞 K)) [L.IsPrime] [L.LiesOver (Ideal.span {(ℓ : ℤ)} : Ideal ℤ)]
    {d : ℕ} (_hd : 1 ≤ d) :
    Function.Injective (zmodToQuotientPrimePow ℓ L d) := by
  intro x y hxy
  rw [← sub_eq_zero] at hxy ⊢
  rw [← map_sub] at hxy
  obtain ⟨m, hm⟩ := ZMod.intCast_surjective (x - y)
  rw [← hm] at hxy ⊢
  have hm0 : Ideal.Quotient.mk (L ^ d) (m : 𝓞 K) = 0 := by
    have : zmodToQuotientPrimePow ℓ L d (m : ZMod _) = Ideal.Quotient.mk (L ^ d) (m : 𝓞 K) :=
      map_intCast (zmodToQuotientPrimePow ℓ L d) m
    rw [← this, hxy]
  rw [Ideal.Quotient.eq_zero_iff_mem, intCast_mem_pow_prime_over_iff ℓ L d m,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd] at hm0
  exact hm0

/-- **Lemma B.1 (`inject_Z_to_OK`, `main.tex:1702`, split case)**: If $\ell$ splits in the quadratic
field $K$, then $e = 1$ and $\mathbb{Z}/\ell^d\mathbb{Z} \to \mathcal{O}_K / \mathcal{L}^d$ is a
ring isomorphism. -/
def inject_Z_to_OK_split_ringEquiv {K : Type*} [Field K] [NumberField K]
    (hK : finrank ℚ K = 2) (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (hsplit : IsPrimeSplitIn K ℓ)
    (L : Ideal (𝓞 K)) [L.IsPrime] [L.LiesOver (Ideal.span {(ℓ : ℤ)} : Ideal ℤ)]
    {d : ℕ} (hd : 1 ≤ d) :
    ZMod (ℓ ^ d) ≃+* (𝓞 K ⧸ L ^ d) := by
  have hef := Ideal.ramificationIdx_eq_one_and_inertiaDeg_eq_one_of_ncard_primesOver_eq_finrank
    (Ideal.span {(ℓ : ℤ)} : Ideal ℤ) L (by rw [RingOfIntegers.rank K, hK]; exact hsplit)
  have he1 : L.ramificationIdx ℤ = 1 := hef.1
  have hf1 : L.inertiaDeg ℤ = 1 := hef.2
  have hceil : (d + L.ramificationIdx ℤ - 1) / L.ramificationIdx ℤ = d := by
    rw [he1]
    omega
  let φ : ZMod (ℓ ^ d) →+* (𝓞 K ⧸ L ^ d) :=
    (zmodToQuotientPrimePow ℓ L d).comp
      (ZMod.ringEquivCongr (congrArg (ℓ ^ ·) hceil.symm)).toRingHom
  have hinj : Function.Injective φ :=
    (inject_Z_to_OK ℓ L hd).comp (ZMod.ringEquivCongr _).injective
  have hP_ne_bot : (Ideal.span {(ℓ : ℤ)} : Ideal ℤ) ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact Int.natCast_ne_zero.mpr hℓ.out.ne_zero
  have hL_ne_bot : L ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hP_ne_bot L
  have : (Ideal.span {(ℓ : ℤ)} : Ideal ℤ).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hℓ.out).irreducible
  have : L.IsMaximal := (inferInstance : L.IsPrime).isMaximal hL_ne_bot
  have hNL : Ideal.absNorm L = ℓ := by
    rw [← Ideal.pow_inertiaDeg ℓ L, hf1, pow_one]
  have hLd_ne_bot : L ^ d ≠ ⊥ := pow_ne_zero d hL_ne_bot
  have : Finite (𝓞 K ⧸ L ^ d) := Ideal.finiteQuotientOfFreeOfNeBot (L ^ d) hLd_ne_bot
  have : NeZero (ℓ ^ d) := ⟨pow_ne_zero d hℓ.out.ne_zero⟩
  have hcard_eq : Nat.card (ZMod (ℓ ^ d)) = Nat.card (𝓞 K ⧸ L ^ d) := by
    have : Infinite (𝓞 K) := by
      have : CharZero (𝓞 K) := inferInstance
      infer_instance
    rw [Nat.card_zmod, ← Ideal.absNorm_eq_natCard, map_pow, hNL]
  have hbij : Function.Bijective φ := by
    let _ := Fintype.ofFinite (𝓞 K ⧸ L ^ d)
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hinj, ?_⟩
    simpa [Nat.card_eq_fintype_card] using hcard_eq
  exact RingEquiv.ofBijective φ hbij

/-- **Corollary B.2 (`inject_Z_to_OK_gps`, `main.tex:1716-1722`, part 1)**: Injective group
homomorphism $\iota : (\mathbb{Z}/\ell^{\lceil d/e \rceil}\mathbb{Z})^\times \hookrightarrow
(\mathcal{O}_K / \mathcal{L}^d)^\times$ mapping $1 \mapsto 1$. -/
def inject_Z_to_OK_gps_hom {K : Type*} [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime]
    (L : Ideal (𝓞 K)) [L.IsPrime] [L.LiesOver (Ideal.span {(ℓ : ℤ)} : Ideal ℤ)] (d : ℕ) :
    (ZMod (ℓ ^ ((d + L.ramificationIdx ℤ - 1) / L.ramificationIdx ℤ)))ˣ →* (𝓞 K ⧸ L ^ d)ˣ :=
  Units.map (zmodToQuotientPrimePow ℓ L d).toMonoidHom

/-- **Corollary B.2 (`inject_Z_to_OK_gps`, `main.tex:1716-1720`)**: Injectivity and $1 \mapsto 1$
for $\iota : (\mathbb{Z}/\ell^{\lceil d/e \rceil}\mathbb{Z})^\times \hookrightarrow
(\mathcal{O}_K / \mathcal{L}^d)^\times$. -/
theorem inject_Z_to_OK_gps {K : Type*} [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime]
    (L : Ideal (𝓞 K)) [L.IsPrime] [L.LiesOver (Ideal.span {(ℓ : ℤ)} : Ideal ℤ)]
    {d : ℕ} (hd : 1 ≤ d) :
    Function.Injective (inject_Z_to_OK_gps_hom ℓ L d) ∧ inject_Z_to_OK_gps_hom ℓ L d 1 = 1 := by
  refine ⟨fun u v huv ↦ Units.ext ?_, map_one _⟩
  exact inject_Z_to_OK ℓ L hd (congrArg Units.val huv)

/-- **Corollary B.2 (`inject_Z_to_OK_gps`, `main.tex:1721`, split case)**: Group isomorphism
$(\mathbb{Z}/\ell^d\mathbb{Z})^\times \simeq (\mathcal{O}_K / \mathcal{L}^d)^\times$ when $\ell$
splits in $K$. -/
def inject_Z_to_OK_gps_split_mulEquiv {K : Type*} [Field K] [NumberField K]
    (hK : finrank ℚ K = 2) (ℓ : ℕ) [Fact ℓ.Prime] (hsplit : IsPrimeSplitIn K ℓ)
    (L : Ideal (𝓞 K)) [L.IsPrime] [L.LiesOver (Ideal.span {(ℓ : ℤ)} : Ideal ℤ)]
    {d : ℕ} (hd : 1 ≤ d) :
    (ZMod (ℓ ^ d))ˣ ≃* (𝓞 K ⧸ L ^ d)ˣ :=
  Units.mapEquiv (inject_Z_to_OK_split_ringEquiv hK ℓ hsplit L hd).toMulEquiv

end Papers.arxiv_2604_11330
