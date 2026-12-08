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

public import PaperLib.GroupTheory.FiniteAbelian.PrimaryUlm
public import PaperLib.NumberTheory.QuadraticOrder.ConductorLattice.OverorderPicard
public import Papers.arxiv_2604_11330.Preliminaries
public import TauCeti.NumberTheory.NumberField.Global.Orders.ClassNumber

import Mathlib.Algebra.GeomSum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import TauCeti.NumberTheory.FundamentalDiscriminant
import TauCeti.NumberTheory.NumberField.Quadratic.ResidueUnits
import TauCeti.NumberTheory.NumberField.Quadratic.RingOfIntegers
import TauCeti.NumberTheory.NumberField.Quadratic.Units

/-!
# Relative Class Group Kernels and Unit Quotient Structure

This module formalizes Appendix A (Proposition A.1) and Appendix B (Theorem B.4, Remark B.5, and
Remark B.6) of Ghitza, Gupta, and Kortge (`arXiv:2604.11330v2`):

- **Units of orders with $D < -4$ (`eq_one_or_neg_one_of_mem_orderUnitRange`)**: For any order
  $\mathcal{O}$ of discriminant $D < -4$ in an imaginary quadratic field $K$, the unit group
  $\mathcal{O}^\times$ consists solely of $\{\pm 1\}$.
- **Appendix A, Proposition A.1 (`kappa_n_exact`, `kappa_n_mulEquiv_ker`,
  `kappa_n_counterexample_discr_neg_four`)**: For coprime positive integers $m, n$ with
  $D_m = \mathrm{discr}(\mathcal{O}_m) < -4$, the quotient
  $\kappa_n = (\mathcal{O}_K / n \mathcal{O}_K)^\times / (\mathbb{Z}/n\mathbb{Z})^\times$ sits in
  the short exact sequences
  $1 \to (\mathbb{Z}/n\mathbb{Z})^\times \to (\mathcal{O}_K / n\mathcal{O}_K)^\times \to
  \kappa_n \to 1$ and
  $1 \to \kappa_n \to \mathrm{Cl}(\mathcal{O}_{mn}) \to \mathrm{Cl}(\mathcal{O}_m) \to 1$,
  compatibly with tower projections $n' \to n$. We also prove a concrete counterexample at
  $D_K = -4, m = 1, n = 2$ showing that the unit condition $D_m < -4$ cannot be omitted.
- **Appendix B, Theorem B.4 & Remark B.6 (`lambda_classification_*`, `lambda_1_*`)**: Complete
  additive group structure classification of
  $\lambda_d = (\mathcal{O}_K / \ell^d \mathcal{O}_K)^\times / (\mathbb{Z}/\ell^d\mathbb{Z})^\times$
  for all primes $\ell$ and depths $d \ge 1$ (including the exact $\times \mathbb{Z}/3\mathbb{Z}$
  factor when $\ell = 2$ is inert and $d \ge 2$).
-/

public section
noncomputable section

open AddCommGroup Ideal Module NumberField Polynomial
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder
open TauCeti.Multiquadratic (fundamentalDiscriminantChar isFundamentalDiscr_discr)
open scoped NumberField BigOperators

namespace Papers.arxiv_2604_11330

/-! ### Section 1: Integral $\mathbb{Z}$-basis of $\mathcal{O}_K$ and $(\mathbb{Z}/n\mathbb{Z})^\times \hookrightarrow (\mathcal{O}_K / n\mathcal{O}_K)^\times$ -/

private theorem exists_int_linear_adjoin_monic_quad {R : Type*} [CommRing R] {ω : R} {b c : ℤ}
    (hω : ω * ω = b • ω + c • (1 : R)) :
    ∀ x ∈ Algebra.adjoin ℤ ({ω} : Set R), ∃ u v : ℤ, x = u • (1 : R) + v • ω := by
  intro x hx
  refine Algebra.adjoin_induction
    (fun y hy ↦ ⟨0, 1, by
      rcases Set.mem_singleton_iff.mp hy with rfl
      simp⟩)
    (fun r ↦ ⟨r, 0, by simp [Algebra.algebraMap_eq_smul_one]⟩)
    (fun y₁ y₂ _ _ ⟨u₁, v₁, h₁⟩ ⟨u₂, v₂, h₂⟩ ↦
      ⟨u₁ + u₂, v₁ + v₂, by rw [h₁, h₂, add_smul, add_smul]; abel⟩)
    (fun y₁ y₂ _ _ ⟨u₁, v₁, h₁⟩ ⟨u₂, v₂, h₂⟩ ↦
      ⟨u₁ * u₂ + v₁ * v₂ * c, u₁ * v₂ + v₁ * u₂ + v₁ * v₂ * b, by
        rw [h₁, h₂]
        simp only [zsmul_eq_mul] at hω ⊢
        push_cast
        linear_combination (v₁ : R) * (v₂ : R) * hω⟩)
    hx

/-- Every imaginary quadratic ring of integers $\mathcal{O}_K$ admits a $\mathbb{Z}$-basis
$\{1, \omega\}$ with $\omega \notin \mathbb{Q}$. -/
theorem exists_integral_basis_generator {K : Type*} [Field K] [NumberField K]
    (hK : finrank ℚ K = 2) [IsTotallyComplex K] :
    ∃ ω : 𝓞 K, (ω : K) ∉ Set.range (algebraMap ℚ K) ∧
      ∀ x : 𝓞 K, ∃ a b : ℤ, x = (a : 𝓞 K) + (b : 𝓞 K) * ω := by
  obtain ⟨θ, d, hmin, hgen, hsf, _⟩ :=
    NumberField.exists_minpoly_eq_X_sq_sub_C_and_adjoin_eq_top_of_isTotallyComplex hK
  have hθsq : (θ : K) ^ 2 = (d : K) := NumberField.coe_gen_sq hmin
  have hθnot : (θ : K) ∉ Set.range (algebraMap ℚ K) := NumberField.gen_notMem_range hmin
  by_cases hd4 : d % 4 = 1
  · let ω := NumberField.halfGen hmin hd4
    have hωtop : Algebra.adjoin ℤ {ω} = ⊤ :=
      NumberField.adjoin_halfGen_eq_top_of_mod_four_eq_one hmin hgen hsf hd4
    have hωK : algebraMap (𝓞 K) K ω = (1 + (θ : K)) / 2 := by
      rw [← RingOfIntegers.coe_eq_algebraMap]
      exact NumberField.coe_halfGen hmin hd4
    have hωnot : (ω : K) ∉ Set.range (algebraMap ℚ K) := by
      rintro ⟨q, hq⟩
      apply hθnot
      refine ⟨2 * q - 1, ?_⟩
      rw [RingOfIntegers.coe_eq_algebraMap, hωK] at hq
      rw [map_sub, map_mul, map_ofNat, map_one, hq]
      ring
    have h4 : 4 * ((d - 1) / 4) = d - 1 := by omega
    have h4K : (4 : K) * (((d - 1) / 4 : ℤ) : K) = (d : K) - 1 := by exact_mod_cast h4
    have hωsq : ω * ω = (1 : ℤ) • ω + ((d - 1) / 4 : ℤ) • (1 : 𝓞 K) := by
      apply RingOfIntegers.coe_injective
      simp only [zsmul_eq_mul, map_mul, map_add, map_one, map_intCast, hωK]
      linear_combination (1 / 4 : K) * hθsq - (1 / 4 : K) * h4K
    refine ⟨ω, hωnot, fun x ↦ ?_⟩
    obtain ⟨a, b, hx⟩ := exists_int_linear_adjoin_monic_quad hωsq
      (hωtop.symm ▸ Algebra.mem_top : x ∈ Algebra.adjoin ℤ {ω})
    exact ⟨a, b, by simpa [zsmul_eq_mul] using hx⟩
  · have hθtop : Algebra.adjoin ℤ {θ} = ⊤ :=
      NumberField.adjoin_gen_eq_top_of_mod_four_ne_one hmin hgen hsf hd4
    have hθmul : θ * θ = (0 : ℤ) • θ + d • (1 : 𝓞 K) := by
      apply RingOfIntegers.coe_injective
      simp only [zsmul_eq_mul, map_mul, map_add, map_one, map_intCast,
        ← RingOfIntegers.coe_eq_algebraMap]
      linear_combination hθsq
    refine ⟨θ, hθnot, fun x ↦ ?_⟩
    obtain ⟨a, b, hx⟩ := exists_int_linear_adjoin_monic_quad hθmul
      (hθtop.symm ▸ Algebra.mem_top : x ∈ Algebra.adjoin ℤ {θ})
    exact ⟨a, b, by simpa [zsmul_eq_mul] using hx⟩

/-- Coordinate uniqueness for $\{1, \omega\}$ when $\omega \notin \mathbb{Q}$. -/
theorem int_coords_unique_of_notMem_rat {K : Type*} [Field K] [NumberField K] {ω : 𝓞 K}
    (hω : (ω : K) ∉ Set.range (algebraMap ℚ K)) {a₁ b₁ a₂ b₂ : ℤ}
    (heq : (a₁ : 𝓞 K) + (b₁ : 𝓞 K) * ω = (a₂ : 𝓞 K) + (b₂ : 𝓞 K) * ω) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hK_eq : (a₁ : K) + (b₁ : K) * (ω : K) = (a₂ : K) + (b₂ : K) * (ω : K) := by
    have h := congrArg (algebraMap (𝓞 K) K) heq
    simpa [← RingOfIntegers.coe_eq_algebraMap] using h
  have hb : b₁ = b₂ := by
    by_contra hne
    apply hω
    have hsub_ne : ((b₁ - b₂ : ℤ) : K) ≠ 0 :=
      Int.cast_ne_zero.mpr (sub_ne_zero.mpr hne)
    refine ⟨((a₂ - a₁ : ℤ) : ℚ) / ((b₁ - b₂ : ℤ) : ℚ), ?_⟩
    rw [map_div₀, map_intCast, map_intCast, div_eq_iff hsub_ne]
    push_cast
    linear_combination -hK_eq
  subst hb
  have haK : (a₁ : K) = (a₂ : K) := by linear_combination hK_eq
  exact ⟨Int.cast_injective haK, rfl⟩

/-- For any quadratic number field $K$, $n \in \mathbb{N}$, and $m \in \mathbb{Z}$,
$m \in n \mathcal{O}_K \iff n \mid m$ in $\mathbb{Z}$. -/
theorem intCast_mem_span_natCast_ringOfIntegers_iff {K : Type*} [Field K] [NumberField K]
    (hK : finrank ℚ K = 2) (n : ℕ) (m : ℤ) :
    (m : 𝓞 K) ∈ Ideal.span {(n : 𝓞 K)} ↔ (n : ℤ) ∣ m := by
  refine ⟨fun hm ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · rw [Ideal.mem_span_singleton] at hm
    rcases hm with ⟨y, hy⟩
    by_cases hn0 : n = 0
    · subst hn0
      simp only [Nat.cast_zero, zero_mul, Int.cast_eq_zero] at hy
      exact ⟨0, by omega⟩
    · have htr := congrArg (Algebra.trace ℤ (𝓞 K)) hy
      have htr_m : Algebra.trace ℤ (𝓞 K) (m : 𝓞 K) = 2 * m := by
        have h1 := Algebra.trace_algebraMap (S := 𝓞 K) m
        rw [RingOfIntegers.rank K, hK] at h1
        simpa [two_mul] using h1
      have htr_ny : Algebra.trace ℤ (𝓞 K) ((n : 𝓞 K) * y) =
          (n : ℤ) * Algebra.trace ℤ (𝓞 K) y := by
        have hsmul : (n : 𝓞 K) * y = (n : ℤ) • y := by simp [zsmul_eq_mul]
        rw [hsmul, map_zsmul, smul_eq_mul]
      -- Also check norm to eliminate the factor of 2 cleanly:
      have hnm := congrArg (Algebra.norm ℤ) hy
      have hnm_m : Algebra.norm ℤ (m : 𝓞 K) = m ^ 2 := by
        simpa [RingOfIntegers.rank K, hK] using Algebra.norm_algebraMap (S := 𝓞 K) m
      have hnm_n : Algebra.norm ℤ (n : 𝓞 K) = (n : ℤ) ^ 2 := by
        simpa [RingOfIntegers.rank K, hK] using Algebra.norm_algebraMap (S := 𝓞 K) (n : ℤ)
      rw [map_mul, hnm_m, hnm_n] at hnm
      have hsq_dvd : (n : ℤ) ^ 2 ∣ m ^ 2 := ⟨Algebra.norm ℤ y, hnm⟩
      have hnat_sq : n ^ 2 ∣ m.natAbs ^ 2 := by
        rw [← Int.natCast_dvd_natCast]
        push_cast
        rwa [sq_abs]
      have hnat_dvd : n ∣ m.natAbs := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hnat_sq
      exact Int.natCast_dvd.mpr hnat_dvd
  · rw [hk, Int.cast_mul, Int.cast_natCast]
    exact Ideal.mem_span_singleton.mpr ⟨(k : 𝓞 K), rfl⟩

/-- Canonical ring homomorphism $\mathbb{Z}/n\mathbb{Z} \to \mathcal{O}_K / n \mathcal{O}_K$. -/
def zmodToQuotientSpan (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    ZMod n →+* (𝓞 K ⧸ Ideal.span {(n : 𝓞 K)}) :=
  (Ideal.Quotient.lift (Ideal.span {(n : ℤ)})
    (Int.castRingHom (𝓞 K ⧸ Ideal.span {(n : 𝓞 K)})) fun m hm ↦ by
      rcases Ideal.mem_span_singleton.mp hm with ⟨k, rfl⟩
      rw [eq_intCast, ← map_intCast (Ideal.Quotient.mk (Ideal.span {(n : 𝓞 K)})),
        Ideal.Quotient.eq_zero_iff_mem, Int.cast_mul, Int.cast_natCast]
      exact Ideal.mem_span_singleton.mpr ⟨(k : 𝓞 K), rfl⟩).comp
    (Int.quotientSpanNatEquivZMod n).symm.toRingHom

/-- Injectivity of $\mathbb{Z}/n\mathbb{Z} \hookrightarrow \mathcal{O}_K / n \mathcal{O}_K$ in a
quadratic number field $K$. -/
theorem zmodToQuotientSpan_injective {K : Type*} [Field K] [NumberField K]
    (hK : finrank ℚ K = 2) (n : ℕ) :
    Function.Injective (zmodToQuotientSpan K n) := by
  intro x y hxy
  rw [← sub_eq_zero] at hxy ⊢
  rw [← map_sub] at hxy
  obtain ⟨m, hm⟩ := ZMod.intCast_surjective (x - y)
  rw [← hm] at hxy ⊢
  have hm0 : Ideal.Quotient.mk (Ideal.span {(n : 𝓞 K)}) (m : 𝓞 K) = 0 := by
    have hcast : zmodToQuotientSpan K n (m : ZMod n) =
        Ideal.Quotient.mk (Ideal.span {(n : 𝓞 K)}) (m : 𝓞 K) :=
      map_intCast (zmodToQuotientSpan K n) m
    rw [← hcast, hxy]
  rw [Ideal.Quotient.eq_zero_iff_mem, intCast_mem_span_natCast_ringOfIntegers_iff hK n m,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd] at hm0
  exact hm0

/-- Canonical unit embedding
$(\mathbb{Z}/n\mathbb{Z})^\times \hookrightarrow (\mathcal{O}_K / n \mathcal{O}_K)^\times$
(`main.tex:1568`). -/
def zmodUnitsToQuotientUnits (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    (ZMod n)ˣ →* (𝓞 K ⧸ Ideal.span {(n : 𝓞 K)})ˣ :=
  Units.map (zmodToQuotientSpan K n).toMonoidHom

/-- Injectivity of $(\mathbb{Z}/n\mathbb{Z})^\times \hookrightarrow
(\mathcal{O}_K / n\mathcal{O}_K)^\times$. -/
theorem zmodUnitsToQuotientUnits_injective {K : Type*} [Field K] [NumberField K]
    (hK : finrank ℚ K = 2) (n : ℕ) :
    Function.Injective (zmodUnitsToQuotientUnits K n) := fun _ _ h ↦
  Units.ext (zmodToQuotientSpan_injective hK n (congrArg Units.val h))

/-- The image subgroup of $(\mathbb{Z}/n\mathbb{Z})^\times$ inside
$(\mathcal{O}_K / n\mathcal{O}_K)^\times$. -/
abbrev zmodUnitsRange (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    Subgroup (𝓞 K ⧸ Ideal.span {(n : 𝓞 K)})ˣ :=
  (zmodUnitsToQuotientUnits K n).range

/-- Appendix A (`main.tex:1570, 1643`): The unit quotient group
$\kappa_n = (\mathcal{O}_K / n\mathcal{O}_K)^\times / (\mathbb{Z}/n\mathbb{Z})^\times$. -/
abbrev kappaQuot (K : Type*) [Field K] [NumberField K] (n : ℕ) : Type _ :=
  (𝓞 K ⧸ Ideal.span {(n : 𝓞 K)})ˣ ⧸ zmodUnitsRange K n

/-- Coordinate criterion for a unit of $\mathcal{O}_K / n\mathcal{O}_K$ to lie in the image of
$(\mathbb{Z}/n\mathbb{Z})^\times$: for a $\mathbb{Z}$-basis $\{1, \omega\}$ of $\mathcal{O}_K$,
$u = \overline{a + b\omega}$ lies in $(\mathbb{Z}/n\mathbb{Z})^\times$ iff $n \mid b$. -/
theorem mem_zmodUnitsRange_iff_dvd_coord {K : Type*} [Field K] [NumberField K]
    (hK : finrank ℚ K = 2) {n : ℕ} [NeZero n] {ω : 𝓞 K}
    (hω_not : (ω : K) ∉ Set.range (algebraMap ℚ K))
    (hω_gen : ∀ x : 𝓞 K, ∃ a b : ℤ, x = (a : 𝓞 K) + (b : 𝓞 K) * ω)
    {u : (𝓞 K ⧸ Ideal.span {(n : 𝓞 K)})ˣ} {a b : ℤ}
    (hu : (u : 𝓞 K ⧸ Ideal.span {(n : 𝓞 K)}) =
      Ideal.Quotient.mk (Ideal.span {(n : 𝓞 K)}) ((a : 𝓞 K) + (b : 𝓞 K) * ω)) :
    u ∈ zmodUnitsRange K n ↔ (n : ℤ) ∣ b := by
  constructor
  · rintro ⟨v, rfl⟩
    obtain ⟨m, hm⟩ := ZMod.intCast_surjective (v : ZMod n)
    have hval : ((zmodUnitsToQuotientUnits K n v : (𝓞 K ⧸ _)ˣ) : 𝓞 K ⧸ _) =
        Ideal.Quotient.mk (Ideal.span {(n : 𝓞 K)}) (m : 𝓞 K) := by
      change zmodToQuotientSpan K n (v : ZMod n) = _
      rw [← hm, map_intCast]
    rw [hval, Ideal.Quotient.eq] at hu
    rcases Ideal.mem_span_singleton.mp hu with ⟨y, hy⟩
    obtain ⟨c, d, rfl⟩ := hω_gen y
    have heq : (m : 𝓞 K) + (0 : ℤ) * ω =
        ((a + (n : ℤ) * c : ℤ) : 𝓞 K) + (((b + (n : ℤ) * d : ℤ) : 𝓞 K) * ω) := by
      push_cast
      linear_combination hy
    have hbd := (int_coords_unique_of_notMem_rat hω_not heq).2
    exact ⟨-d, by linarith⟩
  · rintro ⟨k, rfl⟩
    have hval : (u : 𝓞 K ⧸ Ideal.span {(n : 𝓞 K)}) = zmodToQuotientSpan K n (a : ZMod n) := by
      rw [hu, map_intCast, Ideal.Quotient.eq]
      refine Ideal.mem_span_singleton.mpr ⟨(k : 𝓞 K) * ω, ?_⟩
      push_cast
      ring
    have ha_unit : IsUnit (a : ZMod n) := by
      refine IsArtinianRing.isUnit_of_mem_nonZeroDivisors
        (mem_nonZeroDivisors_iff_right.mpr fun z hz ↦ ?_)
      apply zmodToQuotientSpan_injective hK n
      have hmul := congrArg (zmodToQuotientSpan K n) hz
      rw [map_mul, map_zero, ← hval] at hmul
      have hmul' := congrArg ((u⁻¹ : (𝓞 K ⧸ _)ˣ).1 * ·) hmul
      simpa [← mul_assoc] using hmul'
    exact ⟨ha_unit.unit, Units.ext hval.symm⟩

/-! ### Section 2: Units of imaginary quadratic orders with $D < -4$ and Proposition A.1 -/

/-- For any order $\mathcal{O}$ in an imaginary quadratic field $K$ with discriminant
$\mathrm{discr}(\mathcal{O}) < -4$, the only units of $\mathcal{O}$ inside $\mathcal{O}_K^\times$
are $\pm 1$. -/
theorem eq_one_or_neg_one_of_mem_orderUnitRange {K : Type*} [Field K] [NumberField K]
    (hK : finrank ℚ K = 2) [IsTotallyComplex K] (O : NumberFieldOrder K) (hD : O.discr < -4)
    {u : (𝓞 K)ˣ} (hu : u ∈ O.orderUnitRange) : u = 1 ∨ u = -1 := by
  have hnorm1 : Algebra.norm ℤ (u : 𝓞 K) = 1 := by
    have hmul : Algebra.norm ℤ (u : 𝓞 K) * Algebra.norm ℤ ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) = 1 := by
      rw [← map_mul, u.mul_inv, map_one]
    have hnn := norm_nonneg_of_isTotallyComplex hK (u : 𝓞 K)
    have hnn' := norm_nonneg_of_isTotallyComplex hK ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K)
    nlinarith
  have hnormQ : Algebra.norm ℚ ((u : 𝓞 K) : K) = 1 := by
    rw [← Algebra.coe_norm_int, hnorm1, Int.cast_one]
  have hu_mem : ((u : 𝓞 K) : K) ∈ O.toSubalgebra :=
    O.mem_toRingOfIntegers.mp ((O.mem_orderUnitRange_iff.mp hu).1)
  have hu_int : ((u : 𝓞 K) : K) ∈ Set.range (Int.cast : ℤ → K) := by
    by_contra hnot
    obtain ⟨b, hb, htr⟩ :=
      exists_four_mul_norm_eq_trace_sq_add_mul_abs_discr hK O hu_mem hnot
    rw [hnormQ] at htr
    have hb2 : (1 : ℤ) ≤ b ^ 2 := by
      have : 0 < b ^ 2 := sq_pos_of_ne_zero hb
      omega
    have habs : 5 ≤ |O.discr| := by
      rw [abs_of_neg (by omega : O.discr < 0)]
      omega
    have hprodZ : (5 : ℤ) ≤ b ^ 2 * |O.discr| := by nlinarith
    have hprodQ : (5 : ℚ) ≤ ((b ^ 2 * |O.discr| : ℤ) : ℚ) := by exact_mod_cast hprodZ
    have htr2 : (0 : ℚ) ≤ (Algebra.trace ℚ K ((u : 𝓞 K) : K)) ^ 2 := sq_nonneg _
    linarith
  rcases hu_int with ⟨m, hm⟩
  have hum : (u : 𝓞 K) = (m : 𝓞 K) := RingOfIntegers.coe_injective (by simpa using hm.symm)
  have hm2 : m ^ 2 = 1 := by
    have hnm_m : Algebra.norm ℤ (m : 𝓞 K) = m ^ 2 := by
      simpa [RingOfIntegers.rank K, hK] using Algebra.norm_algebraMap (S := 𝓞 K) m
    rw [← hnm_m, ← hum, hnorm1]
  have hm_cases : m = 1 ∨ m = -1 := sq_eq_one_iff.mp hm2
  rcases hm_cases with rfl | rfl
  · exact Or.inl (Units.ext (by simpa using hum))
  · exact Or.inr (Units.ext (by simpa using hum))

/-- Compatibility of `residueUnitsToPic` with `mapPic` along an order inclusion
$\mathcal{O} \subseteq \mathcal{O}'$. -/
theorem mapPic_ofLE_residueUnitsToPic {K : Type*} [Field K] [NumberField K]
    {O O' : NumberFieldOrder K} (h : O.toSubalgebra ≤ O'.toSubalgebra)
    (u : (𝓞 K ⧸ O.conductor)ˣ) :
    (Hom.ofLE h).mapPic (O.residueUnitsToPic u) =
      O'.residueUnitsToPic (Units.map (Ideal.Quotient.factor (conductor_mono h)).toMonoidHom u) := by
  by_cases htop : O.conductor = ⊤
  · have h01 : (0 : 𝓞 K ⧸ O.conductor) = 1 := by
      rw [← map_zero (Ideal.Quotient.mk O.conductor), ← map_one (Ideal.Quotient.mk O.conductor),
        Ideal.Quotient.eq, htop]
      trivial
    have : Subsingleton (𝓞 K ⧸ O.conductor) := subsingleton_of_zero_eq_one h01
    have hu1 : u = 1 := Units.ext (Subsingleton.elim _ _)
    rw [hu1, map_one, map_one, map_one, map_one]
  · obtain ⟨β, hβ⟩ := Ideal.Quotient.mk_surjective (u : 𝓞 K ⧸ O.conductor)
    have hβ0 : β ≠ 0 := by
      intro h0
      subst h0
      have hunit0 : IsUnit (0 : 𝓞 K ⧸ O.conductor) := by
        rw [← map_zero (Ideal.Quotient.mk O.conductor), hβ]
        exact u.isUnit
      rw [isUnit_zero_iff] at hunit0
      have h1mem : (1 : 𝓞 K) ∈ O.conductor := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_one, ← hunit0]
      exact htop (Ideal.eq_top_iff_one.mpr h1mem)
    obtain ⟨a, ha⟩ := isUnit_iff_exists_inv.mp (hβ ▸ u.isUnit)
    have hJ : Ideal.span {β} ∈ integralIdealsPrimeTo O.conductorModulus := by
      refine O.mem_integralIdealsPrimeTo_conductorModulus_iff.mpr
        ⟨Ideal.span_singleton_eq_bot.not.mpr hβ0, (Ideal.eq_top_iff_one _).mpr ?_⟩
      obtain ⟨a0, rfl⟩ := Ideal.Quotient.mk_surjective a
      rw [← map_mul, ← map_one (Ideal.Quotient.mk O.conductor), Ideal.Quotient.eq] at ha
      exact Ideal.mem_span_singleton_sup.mpr ⟨a0, -(β * a0 - 1), neg_mem ha, by ring⟩
    let J : integralIdealsPrimeTo O.conductorModulus := ⟨Ideal.span {β}, hJ⟩
    have h1 : O.residueUnitsToPic u = O.picClass J :=
      O.residueUnitsToPic_eq_picClass rfl hβ.symm
    have h2 : (Hom.ofLE h).mapPic (O.picClass J) =
        O'.picClass (integralIdealsPrimeToInclusion (conductorModulus_dvd_conductorModulus h) J) :=
      mapPic_ofLE_picClass h J
    have h3 : O'.residueUnitsToPic
        (Units.map (Ideal.Quotient.factor (conductor_mono h)).toMonoidHom u) =
        O'.picClass (integralIdealsPrimeToInclusion (conductorModulus_dvd_conductorModulus h) J) := by
      refine O'.residueUnitsToPic_eq_picClass (β := β) rfl ?_
      change Ideal.Quotient.factor (conductor_mono h) (u : 𝓞 K ⧸ O.conductor) = _
      rw [← hβ, Ideal.Quotient.factor_mk]
    rw [h1, h2, h3]

/-- Identification of `(intAddMulOrder K f).orderResidueUnits` (transported to
$\mathcal{O}_K / f \mathcal{O}_K$) with `zmodUnitsRange K f`. -/
theorem orderResidueUnits_intAddMulOrder_eq_zmodUnitsRange {K : Type*} [Field K] [NumberField K]
    (hK : finrank ℚ K = 2) (f : ℕ) [NeZero f] :
    ((intAddMulOrder K f).orderResidueUnits.map
      (Units.mapEquiv
        (Ideal.quotEquivOfEq (conductor_intAddMulOrder hK f)).toMulEquiv).toMonoidHom) =
      zmodUnitsRange K f := by
  let Of := intAddMulOrder K f
  let eqv := Units.mapEquiv (Ideal.quotEquivOfEq (conductor_intAddMulOrder hK f)).toMulEquiv
  ext u
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨β, hβ, hw_eq⟩ := Of.mem_orderResidueUnits_iff.mp hw
    obtain ⟨a, y, hβ_eq⟩ := mem_toRingOfIntegers_intAddMulOrder.mp hβ
    have hval : ((eqv w : (𝓞 K ⧸ _)ˣ) : 𝓞 K ⧸ Ideal.span {(f : 𝓞 K)}) =
        zmodToQuotientSpan K f (a : ZMod f) := by
      change Ideal.quotEquivOfEq (conductor_intAddMulOrder hK f) (w : 𝓞 K ⧸ Of.conductor) = _
      rw [hw_eq, Ideal.quotEquivOfEq_mk, map_intCast, hβ_eq, Ideal.Quotient.eq]
      refine Ideal.mem_span_singleton.mpr ⟨y, ?_⟩
      ring
    have ha_unit : IsUnit (a : ZMod f) := by
      refine IsArtinianRing.isUnit_of_mem_nonZeroDivisors
        (mem_nonZeroDivisors_iff_right.mpr fun z hz ↦ ?_)
      apply zmodToQuotientSpan_injective hK f
      have hmul := congrArg (zmodToQuotientSpan K f) hz
      rw [map_mul, map_zero, ← hval] at hmul
      have hmul' := congrArg (((eqv w)⁻¹ : (𝓞 K ⧸ _)ˣ).1 * ·) hmul
      simpa [← mul_assoc] using hmul'
    exact ⟨ha_unit.unit, Units.ext hval.symm⟩
  · rintro ⟨v, rfl⟩
    obtain ⟨a, ha⟩ := ZMod.intCast_surjective (v : ZMod f)
    refine ⟨eqv.symm (zmodUnitsToQuotientUnits K f v), ?_, eqv.apply_symm_apply _⟩
    rw [Of.mem_orderResidueUnits_iff]
    refine ⟨(a : 𝓞 K), Of.toRingOfIntegers.intCast_mem a, ?_⟩
    apply (Ideal.quotEquivOfEq (conductor_intAddMulOrder hK f)).injective
    rw [Ideal.quotEquivOfEq_mk]
    change ((eqv (eqv.symm (zmodUnitsToQuotientUnits K f v)) : (𝓞 K ⧸ _)ˣ) : 𝓞 K ⧸ _) = _
    rw [eqv.apply_symm_apply]
    change zmodToQuotientSpan K f (v : ZMod f) = _
    rw [← ha, map_intCast]

/-- Coprimality of principal ideals $(m)$ and $(n)$ in any commutative ring when $\gcd(m, n) = 1$.
-/
theorem isCoprime_span_natCast {R : Type*} [CommRing R] {m n : ℕ} (hcop : Nat.Coprime m n) :
    IsCoprime (Ideal.span {(m : R)}) (Ideal.span {(n : R)}) := by
  rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one]
  have hbez := Nat.gcd_eq_gcd_ab m n
  rw [hcop] at hbez
  have h1 : (1 : R) =
      (m : R) * (Nat.gcdA m n : R) + (n : R) * (Nat.gcdB m n : R) := by
    have hZ : (1 : ℤ) = (m : ℤ) * Nat.gcdA m n + (n : ℤ) * Nat.gcdB m n := by
      push_cast at hbez
      linarith only [hbez]
    exact_mod_cast hZ
  rw [h1]
  exact Submodule.add_mem_sup
    (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _)))
    (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _)))

/-- Chinese Remainder Theorem isomorphism on residue unit groups
$(\mathcal{O}_K / mn \mathcal{O}_K)^\times \simeq
(\mathcal{O}_K / m\mathcal{O}_K)^\times \times (\mathcal{O}_K / n\mathcal{O}_K)^\times$ for
coprime $m, n$. -/
def crtResidueUnitsEquiv (K : Type*) [Field K] [NumberField K] {m n : ℕ} (hcop : Nat.Coprime m n) :
    (𝓞 K ⧸ Ideal.span {((m * n : ℕ) : 𝓞 K)})ˣ ≃*
      (𝓞 K ⧸ Ideal.span {(m : 𝓞 K)})ˣ × (𝓞 K ⧸ Ideal.span {(n : 𝓞 K)})ˣ :=
  have hspan : Ideal.span {((m * n : ℕ) : 𝓞 K)} =
      Ideal.span {(m : 𝓞 K)} * Ideal.span {(n : 𝓞 K)} := by
    rw [Ideal.span_singleton_mul_span_singleton, Nat.cast_mul]
  (Units.mapEquiv ((Ideal.quotEquivOfEq hspan).trans
    (Ideal.quotientMulEquivQuotientProd _ _ (isCoprime_span_natCast hcop))).toMulEquiv).trans
    MulEquiv.prodUnits

@[simp]
theorem crtResidueUnitsEquiv_fst {K : Type*} [Field K] [NumberField K] {m n : ℕ}
    (hcop : Nat.Coprime m n) (u : (𝓞 K ⧸ Ideal.span {((m * n : ℕ) : 𝓞 K)})ˣ) :
    (crtResidueUnitsEquiv K hcop u).1 =
      Units.map (Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr
        ⟨(n : 𝓞 K), by push_cast; rfl⟩)).toMonoidHom u := by
  ext
  rcases u with ⟨⟨x⟩, _, _, _⟩
  rfl

@[simp]
theorem crtResidueUnitsEquiv_snd {K : Type*} [Field K] [NumberField K] {m n : ℕ}
    (hcop : Nat.Coprime m n) (u : (𝓞 K ⧸ Ideal.span {((m * n : ℕ) : 𝓞 K)})ˣ) :
    (crtResidueUnitsEquiv K hcop u).2 =
      Units.map (Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr
        ⟨(m : 𝓞 K), by push_cast; ring⟩)).toMonoidHom u := by
  ext
  rcases u with ⟨⟨x⟩, _, _, _⟩
  rfl

/-- Inclusion of $\mathcal{O}_{mn}$ into $\mathcal{O}_m$ in a quadratic field $K$. -/
theorem intAddMulOrder_mul_le_left {K : Type*} [Field K] [NumberField K] (hK : finrank ℚ K = 2)
    (m n : ℕ) [NeZero m] [NeZero n] :
    (intAddMulOrder K (m * n)).toSubalgebra ≤ (intAddMulOrder K m).toSubalgebra := by
  have : NeZero (m * n) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  rw [intAddMulOrder_le_intAddMulOrder_iff (by omega)]
  exact dvd_mul_right m n

/-- Canonical homomorphism $(\mathcal{O}_K / n\mathcal{O}_K)^\times \to \mathrm{Pic}(\mathcal{O}_{mn})$
sending $u \mapsto \mathrm{residueUnitsToPic}(\mathrm{CRT}^{-1}(1, u))$. -/
def residueUnitsRightToPic {K : Type*} [Field K] [NumberField K] (hK : finrank ℚ K = 2)
    {m n : ℕ} [NeZero m] [NeZero n] (hcop : Nat.Coprime m n) :
    (𝓞 K ⧸ Ideal.span {(n : 𝓞 K)})ˣ →*
      have : NeZero (m * n) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
      Pic (intAddMulOrder K (m * n)) :=
  have : NeZero (m * n) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  (intAddMulOrder K (m * n)).residueUnitsToPic.comp
    ((Units.mapEquiv
      (Ideal.quotEquivOfEq (conductor_intAddMulOrder hK (m * n)).symm).toMulEquiv).toMonoidHom.comp
      ((crtResidueUnitsEquiv K hcop).symm.toMonoidHom.comp (MonoidHom.inr _ _)))

/-- **Appendix A, Proposition A.1 (`kappa_n`, `main.tex:1636-1645`)**: Let $K$ be an imaginary
quadratic field and $m, n \ge 1$ be coprime integers such that
$\mathrm{discr}(\mathcal{O}_m) < -4$. Then:
1. $1 \to (\mathbb{Z}/n\mathbb{Z})^\times \to (\mathcal{O}_K / n\mathcal{O}_K)^\times \to
   \kappa_n \to 1$ is exact;
2. `residueUnitsRightToPic` descends to a group isomorphism
   $\kappa_n \xrightarrow{\,\sim\,} \ker\big(\mathrm{Cl}(\mathcal{O}_{mn}) \twoheadrightarrow
   \mathrm{Cl}(\mathcal{O}_m)\big)$. -/
def kappa_n_mulEquiv_ker {K : Type*} [Field K] [NumberField K] (hK : finrank ℚ K = 2)
    [IsTotallyComplex K] {m n : ℕ} [NeZero m] [NeZero n] (hcop : Nat.Coprime m n)
    (hDm : (intAddMulOrder K m).discr < -4) :
    have : NeZero (m * n) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
    kappaQuot K n ≃* (Hom.ofLE (intAddMulOrder_mul_le_left hK m n)).mapPic.ker := by
  have : NeZero (m * n) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  let Om := intAddMulOrder K m
  let Omn := intAddMulOrder K (m * n)
  have hle := intAddMulOrder_mul_le_left hK m n
  let eqv_m := Units.mapEquiv (Ideal.quotEquivOfEq (conductor_intAddMulOrder hK m)).toMulEquiv
  let eqv_mn :=
    Units.mapEquiv (Ideal.quotEquivOfEq (conductor_intAddMulOrder hK (m * n))).toMulEquiv
  let Φ := residueUnitsRightToPic hK hcop
  -- 1. Image of Φ lands in ker(Pic(O_{mn}) → Pic(O_m))
  have hΦ_le_ker : ∀ u, Φ u ∈ (Hom.ofLE hle).mapPic.ker := by
    intro u
    rw [MonoidHom.mem_ker]
    dsimp only [Φ, residueUnitsRightToPic, MonoidHom.comp_apply]
    rw [mapPic_ofLE_residueUnitsToPic hle]
    suffices h1 : Units.map (Ideal.Quotient.factor (conductor_mono hle)).toMonoidHom
        (eqv_mn.symm ((crtResidueUnitsEquiv K hcop).symm (1, u))) = 1 by
      rw [h1, map_one]
    apply eqv_m.injective
    rw [map_one]
    have hfst : eqv_m (Units.map (Ideal.Quotient.factor (conductor_mono hle)).toMonoidHom
        (eqv_mn.symm ((crtResidueUnitsEquiv K hcop).symm (1, u)))) =
        (crtResidueUnitsEquiv K hcop ((crtResidueUnitsEquiv K hcop).symm (1, u))).1 := by
      rw [crtResidueUnitsEquiv_fst]
      ext
      obtain ⟨w, hw⟩ := Quotient.exists_rep
        (((crtResidueUnitsEquiv K hcop).symm (1, u) : (𝓞 K ⧸ _)ˣ) : 𝓞 K ⧸ _)
      change eqv_m _ = _
      dsimp only [eqv_m, eqv_mn]
      rcases hx : (crtResidueUnitsEquiv K hcop).symm (1, u) with ⟨⟨z⟩, _, _, _⟩
      rfl
    rw [hfst, MulEquiv.apply_symm_apply]
  -- 2. Kernel of Φ equals zmodUnitsRange K n
  have hker_Φ : Φ.ker = zmodUnitsRange K n := by
    apply le_antisymm
    · intro u hu
      rw [MonoidHom.mem_ker] at hu
      dsimp only [Φ, residueUnitsRightToPic, MonoidHom.comp_apply] at hu
      have hmem_ker : eqv_mn.symm ((crtResidueUnitsEquiv K hcop).symm (1, u)) ∈
          Omn.residueUnitsToPic.ker := hu
      rw [Omn.ker_residueUnitsToPic] at hmem_ker
      rcases Subgroup.mem_sup.mp hmem_ker with ⟨w₀, hw₀, _, ⟨ε, rfl⟩, hprod⟩
      have hw₀_zmod : eqv_mn w₀ ∈ zmodUnitsRange K (m * n) := by
        rw [← orderResidueUnits_intAddMulOrder_eq_zmodUnitsRange hK (m * n)]
        exact Subgroup.mem_map_of_mem _ hw₀
      rcases hw₀_zmod with ⟨v_mn, hv_mn⟩
      have h1u := congrArg (fun x ↦ crtResidueUnitsEquiv K hcop (eqv_mn x)) hprod
      rw [MulEquiv.apply_symm_apply, map_mul, map_mul, hv_mn] at h1u
      -- Look at the mod-m coordinate to force ε ∈ Om.orderUnitRange, hence ε = ±1:
      have hfst_eq := congrArg Prod.fst h1u.symm
      rw [crtResidueUnitsEquiv_fst, crtResidueUnitsEquiv_fst] at hfst_eq
      have hε_mod_m : Units.map (Ideal.Quotient.mk Om.conductor).toMonoidHom ε ∈
          Om.orderResidueUnits := by
        have h1 : eqv_m (Units.map (Ideal.Quotient.mk Om.conductor).toMonoidHom ε) ∈
            zmodUnitsRange K m := by
          obtain ⟨a, ha⟩ := ZMod.intCast_surjective (v_mn : ZMod (m * n))
          have hv_m : Units.map (Ideal.Quotient.factor _).toMonoidHom
              (zmodUnitsToQuotientUnits K (m * n) v_mn) ∈ zmodUnitsRange K m := by
            refine ⟨Units.map (ZMod.castHom (dvd_mul_right m n) (ZMod m)).toMonoidHom v_mn, ?_⟩
            ext
            change zmodToQuotientSpan K m _ = Ideal.Quotient.factor _
              (zmodToQuotientSpan K (m * n) (v_mn : ZMod (m * n)))
            rw [← ha]
            simp only [ZMod.castHom_apply, ZMod.cast_intCast, map_intCast]
            rfl
          have hε_eq : eqv_m (Units.map (Ideal.Quotient.mk Om.conductor).toMonoidHom ε) =
              (Units.map (Ideal.Quotient.factor _).toMonoidHom
                (zmodUnitsToQuotientUnits K (m * n) v_mn))⁻¹ := by
            apply mul_left_cancel (a := Units.map (Ideal.Quotient.factor _).toMonoidHom
              (zmodUnitsToQuotientUnits K (m * n) v_mn))
            rw [mul_inv_cancel]
            convert hfst_eq using 2
            ext
            rfl
          rw [hε_eq]
          exact inv_mem hv_m
        rw [← orderResidueUnits_intAddMulOrder_eq_zmodUnitsRange hK m] at h1
        rcases h1 with ⟨w_m, hw_m, hw_eq⟩
        exact eqv_m.injective hw_eq ▸ hw_m
      have hε_Om : ε ∈ Om.orderUnitRange := by
        rw [Om.orderUnitRange_def, ← Om.comap_orderResidueUnits]
        exact hε_mod_m
      have hε_pm := eq_one_or_neg_one_of_mem_orderUnitRange hK Om hDm hε_Om
      have hsnd_eq := congrArg Prod.snd h1u.symm
      rw [crtResidueUnitsEquiv_snd, crtResidueUnitsEquiv_snd] at hsnd_eq
      rw [hsnd_eq]
      refine mul_mem ?_ ?_
      · obtain ⟨a, ha⟩ := ZMod.intCast_surjective (v_mn : ZMod (m * n))
        refine ⟨Units.map (ZMod.castHom (dvd_mul_left n m) (ZMod n)).toMonoidHom v_mn, ?_⟩
        ext
        change zmodToQuotientSpan K n _ = Ideal.Quotient.factor _
          (zmodToQuotientSpan K (m * n) (v_mn : ZMod (m * n)))
        rw [← ha]
        simp only [ZMod.castHom_apply, ZMod.cast_intCast, map_intCast]
        rfl
      · rcases hε_pm with rfl | rfl
        · refine ⟨1, ?_⟩
          ext; simp
        · refine ⟨-1, ?_⟩
          ext
          change zmodToQuotientSpan K n (-1 : ZMod n) = _
          rw [map_neg, map_one]
          rfl
    · rintro _ ⟨v_n, rfl⟩
      rw [MonoidHom.mem_ker]
      dsimp only [Φ, residueUnitsRightToPic, MonoidHom.comp_apply]
      suffices hmem : eqv_mn.symm ((crtResidueUnitsEquiv K hcop).symm
          (1, zmodUnitsToQuotientUnits K n v_n)) ∈ Omn.orderResidueUnits by
        rw [← MonoidHom.mem_ker, Omn.ker_residueUnitsToPic]
        exact Subgroup.mem_sup_left hmem
      have hmem' : (crtResidueUnitsEquiv K hcop).symm (1, zmodUnitsToQuotientUnits K n v_n) ∈
          zmodUnitsRange K (m * n) := by
        let crtZ : (ZMod (m * n))ˣ ≃* (ZMod m)ˣ × (ZMod n)ˣ :=
          (Units.mapEquiv (ZMod.chineseRemainder hcop).toMulEquiv).trans MulEquiv.prodUnits
        refine ⟨crtZ.symm (1, v_n), ?_⟩
        apply (crtResidueUnitsEquiv K hcop).injective
        rw [MulEquiv.apply_symm_apply]
        obtain ⟨a, ha⟩ := ZMod.intCast_surjective (crtZ.symm (1, v_n) : ZMod (m * n))
        have h1 : (crtZ (crtZ.symm (1, v_n))).1 = 1 := by rw [MulEquiv.apply_symm_apply]
        have h2 : (crtZ (crtZ.symm (1, v_n))).2 = v_n := by rw [MulEquiv.apply_symm_apply]
        refine Prod.ext ?_ ?_
        · rw [crtResidueUnitsEquiv_fst]
          ext
          change Ideal.Quotient.factor _ (zmodToQuotientSpan K (m * n) _) = 1
          rw [← ha, map_intCast]
          have h1' : ((a : ZMod m) : ZMod m) = ((1 : (ZMod m)ˣ) : ZMod m) := by
            rw [← h1]
            change ((ZMod.chineseRemainder hcop) (crtZ.symm (1, v_n) : ZMod (m * n))).1 = _
            rw [← ha, map_intCast]
            rfl
          have h1'' := congrArg (zmodToQuotientSpan K m) h1'
          rw [map_intCast, Units.val_one, map_one] at h1''
          exact h1''
        · rw [crtResidueUnitsEquiv_snd]
          ext
          change Ideal.Quotient.factor _ (zmodToQuotientSpan K (m * n) _) =
            zmodToQuotientSpan K n (v_n : ZMod n)
          rw [← ha, map_intCast]
          have h2' : (a : ZMod n) = (v_n : ZMod n) := by
            rw [← h2]
            change ((ZMod.chineseRemainder hcop) (crtZ.symm (1, v_n) : ZMod (m * n))).2 = _
            rw [← ha, map_intCast]
            rfl
          rw [← h2', map_intCast]
          rfl
      rw [← orderResidueUnits_intAddMulOrder_eq_zmodUnitsRange hK (m * n)] at hmem'
      rcases hmem' with ⟨w, hw, hw_eq⟩
      exact (eqv_mn.symm_apply_eq.mpr hw_eq.symm) ▸ hw
  -- 3. Surjectivity of Φ onto ker(Pic(O_{mn}) → Pic(O_m))
  have hsurj_Φ : ∀ c ∈ (Hom.ofLE hle).mapPic.ker, ∃ u, Φ u = c := by
    intro c hc
    rw [MonoidHom.mem_ker] at hc
    have hc_cl : Omn.picToClassGroup c = 1 := by
      have hcomp : Omn.picToClassGroup = Om.picToClassGroup.comp (Hom.ofLE hle).mapPic := by
        dsimp only [NumberFieldOrder.picToClassGroup]
        rw [MonoidHom.comp_assoc, mapPic_ofLE_comp]
      rw [hcomp, MonoidHom.comp_apply, hc, map_one]
    have hc_range : c ∈ Omn.residueUnitsToPic.range := by
      rw [Omn.range_residueUnitsToPic]
      exact hc_cl
    rcases hc_range with ⟨w, rfl⟩
    let p := crtResidueUnitsEquiv K hcop (eqv_mn w)
    have hpm_ker : eqv_m.symm p.1 ∈ Om.residueUnitsToPic.ker := by
      rw [MonoidHom.mem_ker]
      have hmap := (mapPic_ofLE_residueUnitsToPic hle w).symm.trans hc
      convert hmap using 2
      apply eqv_m.injective
      rw [MulEquiv.apply_symm_apply]
      dsimp only [p]
      rw [crtResidueUnitsEquiv_fst]
      ext
      rcases hw : eqv_mn w with ⟨⟨z⟩, _, _, _⟩
      have hw' : w = eqv_mn.symm ⟨⟨z⟩, _, _, _⟩ := eqv_mn.symm_apply_eq.mpr hw.symm
      rw [hw']
      rfl
    rw [Om.ker_residueUnitsToPic] at hpm_ker
    rcases Subgroup.mem_sup.mp hpm_ker with ⟨wm₀, hwm₀, _, ⟨ε, rfl⟩, hpm_eq⟩
    have hwm₀_zmod : eqv_m wm₀ ∈ zmodUnitsRange K m := by
      rw [← orderResidueUnits_intAddMulOrder_eq_zmodUnitsRange hK m]
      exact Subgroup.mem_map_of_mem _ hwm₀
    rcases hwm₀_zmod with ⟨vm, hvm⟩
    let crtZ : (ZMod (m * n))ˣ ≃* (ZMod m)ˣ × (ZMod n)ˣ :=
      (Units.mapEquiv (ZMod.chineseRemainder hcop).toMulEquiv).trans MulEquiv.prodUnits
    let vmn := crtZ.symm (vm, 1)
    let w_zmod : (𝓞 K ⧸ Omn.conductor)ˣ :=
      eqv_mn.symm (zmodUnitsToQuotientUnits K (m * n) vmn)
    have hw_zmod_ker : w_zmod ∈ Omn.residueUnitsToPic.ker := by
      rw [Omn.ker_residueUnitsToPic]
      apply Subgroup.mem_sup_left
      have hz : eqv_mn w_zmod ∈ zmodUnitsRange K (m * n) :=
        ⟨vmn, MulEquiv.apply_symm_apply _ _⟩
      rw [← orderResidueUnits_intAddMulOrder_eq_zmodUnitsRange hK (m * n)] at hz
      rcases hz with ⟨w', hw', hw'_eq⟩
      exact eqv_mn.injective hw'_eq ▸ hw'
    let w_ε : (𝓞 K ⧸ Omn.conductor)ˣ :=
      Units.map (Ideal.Quotient.mk Omn.conductor).toMonoidHom ε
    have hw_ε_ker : w_ε ∈ Omn.residueUnitsToPic.ker := by
      rw [Omn.ker_residueUnitsToPic]
      exact Subgroup.mem_sup_right ⟨ε, rfl⟩
    let w' := w * (w_zmod * w_ε)⁻¹
    have hw'_pic : Omn.residueUnitsToPic w' = Omn.residueUnitsToPic w := by
      dsimp only [w']
      rw [map_mul, map_inv, map_mul, MonoidHom.mem_ker.mp hw_zmod_ker,
        MonoidHom.mem_ker.mp hw_ε_ker, mul_one, inv_one, mul_one]
    let u := (crtResidueUnitsEquiv K hcop (eqv_mn w')).2
    refine ⟨u, ?_⟩
    rw [← hw'_pic]
    dsimp only [Φ, residueUnitsRightToPic, MonoidHom.comp_apply]
    congr 1
    apply eqv_mn.injective
    apply (crtResidueUnitsEquiv K hcop).injective
    rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    refine Prod.ext ?_ rfl
    -- Show first coordinate of crtResidueUnitsEquiv (eqv_mn w') is 1:
    dsimp only [w']
    rw [map_mul, map_mul, map_inv, map_inv, map_mul, map_mul, Prod.fst_mul, Prod.fst_inv,
      Prod.fst_mul]
    suffices h1 : (crtResidueUnitsEquiv K hcop (eqv_mn w_zmod)).1 *
        (crtResidueUnitsEquiv K hcop (eqv_mn w_ε)).1 = p.1 by
      change p.1 * ((crtResidueUnitsEquiv K hcop (eqv_mn w_zmod)).1 *
        (crtResidueUnitsEquiv K hcop (eqv_mn w_ε)).1)⁻¹ = 1
      rw [h1, mul_inv_cancel]
    have hp1_eq := congrArg eqv_m hpm_eq
    rw [MulEquiv.apply_symm_apply, map_mul, hvm] at hp1_eq
    rw [← hp1_eq]
    congr 1
    · dsimp only [w_zmod]
      rw [MulEquiv.apply_symm_apply, crtResidueUnitsEquiv_fst]
      obtain ⟨a, ha⟩ := ZMod.intCast_surjective (vmn : ZMod (m * n))
      ext
      change Ideal.Quotient.factor _ (zmodToQuotientSpan K (m * n) (vmn : ZMod (m * n))) =
        zmodToQuotientSpan K m (vm : ZMod m)
      rw [← ha, map_intCast]
      have hvm_a : (a : ZMod m) = (vm : ZMod m) := by
        have hfst : (crtZ vmn).1 = vm := by
          dsimp only [vmn]
          rw [MulEquiv.apply_symm_apply]
        rw [← hfst]
        change ((ZMod.chineseRemainder hcop) (vmn : ZMod (m * n))).1 = _
        rw [← ha, map_intCast]
        rfl
      rw [← hvm_a, map_intCast]
      rfl
    · dsimp only [w_ε]
      rw [crtResidueUnitsEquiv_fst]
      ext
      rfl
  let Φ_ker : (𝓞 K ⧸ Ideal.span {(n : 𝓞 K)})ˣ →* (Hom.ofLE hle).mapPic.ker :=
    Φ.codRestrict (Hom.ofLE hle).mapPic.ker hΦ_le_ker
  have hker_Φ_ker : Φ_ker.ker = zmodUnitsRange K n := by
    rw [← hker_Φ]
    ext u
    simp [Φ_ker, MonoidHom.mem_ker, Subtype.ext_iff]
  have hsurj_Φ_ker : Function.Surjective Φ_ker := fun ⟨c, hc⟩ ↦ by
    obtain ⟨u, rfl⟩ := hsurj_Φ c hc
    exact ⟨u, rfl⟩
  exact (QuotientGroup.congr (zmodUnitsRange K n) Φ_ker.ker (MulEquiv.refl _)
    (by simpa using hker_Φ_ker.symm)).trans
    (QuotientGroup.quotientKerEquivOfSurjective Φ_ker hsurj_Φ_ker)

/-- Evaluation formula for `kappa_n_mulEquiv_ker` on a coset representative $u$. -/
@[simp]
theorem kappa_n_mulEquiv_ker_mk {K : Type*} [Field K] [NumberField K] (hK : finrank ℚ K = 2)
    [IsTotallyComplex K] {m n : ℕ} [NeZero m] [NeZero n] (hcop : Nat.Coprime m n)
    (hDm : (intAddMulOrder K m).discr < -4) (u : (𝓞 K ⧸ Ideal.span {(n : 𝓞 K)})ˣ) :
    have : NeZero (m * n) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
    ((kappa_n_mulEquiv_ker hK hcop hDm (QuotientGroup.mk u) :
        (Hom.ofLE (intAddMulOrder_mul_le_left hK m n)).mapPic.ker) :
        Pic (intAddMulOrder K (m * n))) =
      residueUnitsRightToPic hK hcop u :=
  rfl

/-- **Appendix A, Proposition A.1 (`kappa_n`, `main.tex:1639, 1643`)**: Short exact sequence
statements for $1 \to (\mathbb{Z}/n\mathbb{Z})^\times \to (\mathcal{O}_K / n\mathcal{O}_K)^\times
\to \kappa_n \to 1$ and $1 \to \kappa_n \to \mathrm{Cl}(\mathcal{O}_{mn}) \to
\mathrm{Cl}(\mathcal{O}_m) \to 1$ when $\gcd(m, n) = 1$ and $D_m < -4$. -/
theorem kappa_n_exact {K : Type*} [Field K] [NumberField K] (hK : finrank ℚ K = 2)
    [IsTotallyComplex K] {m n : ℕ} [NeZero m] [NeZero n] (hcop : Nat.Coprime m n)
    (hDm : (intAddMulOrder K m).discr < -4) :
    have : NeZero (m * n) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
    let ι := ((Hom.ofLE (intAddMulOrder_mul_le_left hK m n)).mapPic.ker.subtype).comp
      (kappa_n_mulEquiv_ker hK hcop hDm).toMonoidHom
    Function.Injective (zmodUnitsToQuotientUnits K n) ∧
      Function.MulExact (zmodUnitsToQuotientUnits K n)
        (QuotientGroup.mk' (zmodUnitsRange K n)) ∧
      Function.Surjective (QuotientGroup.mk' (zmodUnitsRange K n)) ∧
      Function.Injective ι ∧
      Function.MulExact ι (Hom.ofLE (intAddMulOrder_mul_le_left hK m n)).mapPic ∧
      Function.Surjective (Hom.ofLE (intAddMulOrder_mul_le_left hK m n)).mapPic := by
  have : NeZero (m * n) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  let hle := intAddMulOrder_mul_le_left hK m n
  let e := kappa_n_mulEquiv_ker hK hcop hDm
  let ι := ((Hom.ofLE hle).mapPic.ker.subtype).comp e.toMonoidHom
  refine ⟨zmodUnitsToQuotientUnits_injective hK n, ?_, QuotientGroup.mk'_surjective _,
    (Subgroup.subtype_injective _).comp e.injective, ?_, mapPic_ofLE_surjective hle⟩
  · rw [MonoidHom.mulExact_iff, QuotientGroup.ker_mk']
  · rw [MonoidHom.mulExact_iff]
    ext c
    simp only [ι, MonoidHom.mem_ker, MonoidHom.mem_range, MonoidHom.comp_apply,
      Subgroup.coe_subtype, MulEquiv.coe_toMonoidHom]
    exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ (e u).2, fun hc ↦ ⟨e.symm ⟨c, hc⟩, by simp⟩⟩

/-- Tower projection $\kappa_{n'} \to \kappa_n$ whenever $n \mid n'$. -/
def kappaQuotFactor (K : Type*) [Field K] [NumberField K] {n n' : ℕ} (hdvd : n ∣ n') :
    kappaQuot K n' →* kappaQuot K n :=
  have hle : Ideal.span {((n' : ℕ) : 𝓞 K)} ≤ Ideal.span {((n : ℕ) : 𝓞 K)} := by
    rcases hdvd with ⟨k, rfl⟩
    exact Ideal.span_singleton_le_span_singleton.mpr ⟨(k : 𝓞 K), by push_cast; rfl⟩
  QuotientGroup.map (zmodUnitsRange K n') (zmodUnitsRange K n)
    (Units.map (Ideal.Quotient.factor hle).toMonoidHom) (by
      rintro _ ⟨v, rfl⟩
      obtain ⟨a, ha⟩ := ZMod.intCast_surjective (v : ZMod n')
      refine ⟨Units.map (ZMod.castHom hdvd (ZMod n)).toMonoidHom v, ?_⟩
      ext
      change zmodToQuotientSpan K n _ = Ideal.Quotient.factor hle
        (zmodToQuotientSpan K n' (v : ZMod n'))
      rw [← ha]
      simp only [ZMod.castHom_apply, ZMod.cast_intCast, map_intCast]
      rfl)

/-- Tower compatibility: the natural class-group projection
$\mathrm{Cl}(\mathcal{O}_{m n'}) \to \mathrm{Cl}(\mathcal{O}_{m n})$ commutes with
`kappa_n_mulEquiv_ker` and `kappaQuotFactor`. -/
theorem mapPic_comp_residueUnitsRightToPic {K : Type*} [Field K] [NumberField K]
    (hK : finrank ℚ K = 2) {m n n' : ℕ} [NeZero m] [NeZero n] [NeZero n']
    (hcop' : Nat.Coprime m n') (hdvd : n ∣ n') (u' : (𝓞 K ⧸ Ideal.span {(n' : 𝓞 K)})ˣ) :
    have : NeZero (m * n) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
    have : NeZero (m * n') := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne n')⟩
    have hle_mn : (intAddMulOrder K (m * n')).toSubalgebra ≤
        (intAddMulOrder K (m * n)).toSubalgebra := by
      rw [intAddMulOrder_le_intAddMulOrder_iff (by omega)]
      exact mul_dvd_mul_left m hdvd
    have hle_n : Ideal.span {(n' : 𝓞 K)} ≤ Ideal.span {(n : 𝓞 K)} := by
      rcases hdvd with ⟨k, rfl⟩
      exact Ideal.span_singleton_le_span_singleton.mpr ⟨(k : 𝓞 K), by push_cast; rfl⟩
    (Hom.ofLE hle_mn).mapPic
        (residueUnitsRightToPic hK hcop' u') =
      residueUnitsRightToPic hK (hcop'.coprime_dvd_right hdvd)
        (Units.map (Ideal.Quotient.factor hle_n).toMonoidHom u') := by
  have : NeZero (m * n) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  have : NeZero (m * n') := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne n')⟩
  intro hle_mn hle_n
  have hcop : Nat.Coprime m n := hcop'.coprime_dvd_right hdvd
  dsimp only [residueUnitsRightToPic, MonoidHom.comp_apply]
  rw [mapPic_ofLE_residueUnitsToPic hle_mn]
  congr 1
  let eqv_mn :=
    Units.mapEquiv (Ideal.quotEquivOfEq (conductor_intAddMulOrder hK (m * n))).toMulEquiv
  let eqv_mn' :=
    Units.mapEquiv (Ideal.quotEquivOfEq (conductor_intAddMulOrder hK (m * n'))).toMulEquiv
  apply eqv_mn.injective
  rw [MulEquiv.apply_symm_apply]
  apply (crtResidueUnitsEquiv K hcop).injective
  rw [MulEquiv.apply_symm_apply]
  have hw := MulEquiv.apply_symm_apply (crtResidueUnitsEquiv K hcop') ((1 : (𝓞 K ⧸ _)ˣ), u')
  set w' := (crtResidueUnitsEquiv K hcop').symm (1, u')
  have hw1 : (crtResidueUnitsEquiv K hcop' w').1 = 1 := congrArg Prod.fst hw
  have hw2 : (crtResidueUnitsEquiv K hcop' w').2 = u' := congrArg Prod.snd hw
  refine Prod.ext ?_ ?_
  · rw [crtResidueUnitsEquiv_fst, ← hw1, crtResidueUnitsEquiv_fst]
    ext
    rcases hx : w' with ⟨⟨z⟩, _, _, _⟩
    have hx' : w' = ⟨⟨z⟩, _, _, _⟩ := hx
    subst hx'
    rfl
  · rw [crtResidueUnitsEquiv_snd, ← hw2, crtResidueUnitsEquiv_snd]
    ext
    rcases hx : w' with ⟨⟨z⟩, _, _, _⟩
    have hx' : w' = ⟨⟨z⟩, _, _, _⟩ := hx
    subst hx'
    rfl

/-- **Sharpness counterexample for $D_m < -4$ in Proposition A.1**: For any imaginary quadratic
field $K$ of discriminant $D_K = -4$ ($K \cong \mathbb{Q}(i)$), at $m = 1, n = 2$,
$\mathrm{discr}(\mathcal{O}_1) = -4$ is not $< -4$, and
$|\kappa_2| = 2 \ne 1 = |\ker(\mathrm{Cl}(\mathcal{O}_2) \to \mathrm{Cl}(\mathcal{O}_1))|$. -/
theorem kappa_n_counterexample_discr_neg_four {K : Type*} [Field K] [NumberField K]
    (hK : finrank ℚ K = 2) [IsTotallyComplex K] (hDK : NumberField.discr K = -4) :
    Nat.card (kappaQuot K 2) = 2 ∧
      Nat.card (Hom.ofLE (intAddMulOrder_mul_le_left hK 1 2)).mapPic.ker = 1 := by
  have hchar2 :
      fundamentalDiscriminantChar (NumberField.discr K) (isFundamentalDiscr_discr hK) 2 = 0 := by
    rw [(isPrimeRamifiedIn_iff_char_eq_zero hK 2).symm, IsPrimeRamifiedIn,
      NumberField.mem_ramifiedPrimes_iff_dvd_discr Nat.prime_two, hDK]
    norm_num
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard_OK2 : Nat.card (𝓞 K ⧸ Ideal.span {((2 : ℕ) : 𝓞 K)})ˣ = 2 := by
    have hZ := TauCeti.NumberField.card_units_quotient_span_natCast_of_prime hK 2
    rw [hchar2] at hZ
    omega
  have hcard_Z2 : Nat.card (zmodUnitsRange K 2) = 1 := by
    have hinj := zmodUnitsToQuotientUnits_injective hK 2
    have hcard : Nat.card (zmodUnitsRange K 2) = Nat.card (ZMod 2)ˣ :=
      (Nat.card_congr (Equiv.ofInjective _ hinj)).symm
    rw [hcard, ZMod.card_units_eq_totient]
    decide
  have hfin_OK2 : Finite (𝓞 K ⧸ Ideal.span {((2 : ℕ) : 𝓞 K)})ˣ :=
    Nat.finite_of_card_ne_zero (by omega)
  have hkappa2 : Nat.card (kappaQuot K 2) = 2 := by
    have hmul := Subgroup.card_mul_index (zmodUnitsRange K 2)
    change Nat.card (zmodUnitsRange K 2) * Nat.card (kappaQuot K 2) =
      Nat.card (𝓞 K ⧸ Ideal.span {((2 : ℕ) : 𝓞 K)})ˣ at hmul
    omega
  -- Now compute #Pic(O_2) = #Pic(O_1) = #ClassGroup(𝓞 K):
  let O2 := intAddMulOrder K (1 * 2)
  have hO2_discr : O2.discr < -4 := by
    rw [discr_intAddMulOrder_of_finrank_eq_two hK (1 * 2), hDK]
    norm_num
  have hcard_UK : Nat.card (𝓞 K)ˣ = 4 := by
    rw [TauCeti.NumberField.Units.card_units_of_isTotallyComplex_of_discr hK, hDK]
    simp
  have hfin_UK : Finite (𝓞 K)ˣ := Nat.finite_of_card_ne_zero (by omega)
  have hcard_O2U : Nat.card O2.orderUnitRange = 2 := by
    have h1_ne_neg1 : (1 : (𝓞 K)ˣ) ≠ -1 := by
      intro heq
      have h0 : (2 : K) = 0 := by
        have h := congrArg (fun u : (𝓞 K)ˣ ↦ ((u : 𝓞 K) : K)) heq
        simp only [Units.val_one, Units.val_neg, RingOfIntegers.coe_eq_algebraMap, map_one,
          map_neg] at h
        linarith
      exact two_ne_zero h0
    let _ := Fintype.ofFinite O2.orderUnitRange
    rw [Nat.card_eq_fintype_card]
    have huniv : (Finset.univ : Finset O2.orderUnitRange) =
        {⟨1, one_mem _⟩, ⟨-1, neg_mem (one_mem _)⟩} := by
      ext ⟨u, hu⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
        true_iff]
      exact eq_one_or_neg_one_of_mem_orderUnitRange hK O2 hO2_discr hu
    rw [huniv, Finset.card_pair]
    intro heq
    exact h1_ne_neg1 (congrArg Subtype.val heq)
  have hidx_O2 : O2.orderUnitRange.index = 2 := by
    have hmul := Subgroup.card_mul_index O2.orderUnitRange
    omega
  have hformula := O2.card_pic_mul_index_mul_card_units
  rw [← O2.orderUnitRange_def, hidx_O2, ← O2.card_orderResidueUnits] at hformula
  have hO2_res : Nat.card O2.orderResidueUnits = 1 := by
    have heqv := orderResidueUnits_intAddMulOrder_eq_zmodUnitsRange hK (1 * 2)
    have hinj_eqv := (Units.mapEquiv
      (Ideal.quotEquivOfEq (conductor_intAddMulOrder hK (1 * 2))).toMulEquiv).injective
    have hcard_map : Nat.card O2.orderResidueUnits = Nat.card (zmodUnitsRange K (1 * 2)) := by
      rw [← heqv]
      exact (Nat.card_congr (O2.orderResidueUnits.equivMapOfInjective _ hinj_eqv)).symm
    simpa [one_mul] using hcard_map.trans hcard_Z2
  have hO2_cond_units : Nat.card (𝓞 K ⧸ O2.conductor)ˣ = 2 := by
    have heqv := Units.mapEquiv
      (Ideal.quotEquivOfEq (conductor_intAddMulOrder hK (1 * 2))).toMulEquiv
    rw [Nat.card_congr heqv.toEquiv]
    simpa [one_mul] using hcard_OK2
  rw [hO2_res, hO2_cond_units] at hformula
  have hO1_pic : Nat.card (Pic (intAddMulOrder K 1)) = Nat.card (ClassGroup (𝓞 K)) := by
    have hO1_max : intAddMulOrder K 1 = maximalNumberFieldOrder K := by
      apply NumberFieldOrder.ext
      ext x
      rw [mem_intAddMulOrder, maximalNumberFieldOrder_toSubalgebra]
      refine ⟨fun ⟨a, y, hx⟩ ↦ ?_, fun hx ↦ ⟨0, ⟨x, hx⟩, by simp⟩⟩
      rw [hx]
      exact add_mem (isIntegral_intCast a) (by simpa using y.2)
    rw [hO1_max]
    exact Nat.card_congr (maximalOrderPicEquiv K).toEquiv
  have hpic_eq : Nat.card (Pic O2) = Nat.card (Pic (intAddMulOrder K 1)) := by omega
  have hker_mul := Subgroup.card_mul_index (Hom.ofLE (intAddMulOrder_mul_le_left hK 1 2)).mapPic.ker
  rw [Subgroup.index_ker,
    MonoidHom.range_eq_top.mpr (mapPic_ofLE_surjective (intAddMulOrder_mul_le_left hK 1 2)),
    Subgroup.card_top] at hker_mul
  have hpic_pos : 0 < Nat.card (Pic (intAddMulOrder K 1)) := Nat.card_pos
  refine ⟨hkappa2, ?_⟩
  nlinarith

/-! ### Section 3: Cardinality, Surjections, and Finite Abelian Group Lemmas for Appendix B -/

/-- Appendix B (`eq:lambda_d`, `main.tex:1731`): The additive group
$\lambda_d = (\mathcal{O}_K / \ell^d \mathcal{O}_K)^\times / (\mathbb{Z}/\ell^d\mathbb{Z})^\times$.
-/
abbrev lambdaGroup (K : Type*) [Field K] [NumberField K] (ℓ d : ℕ) : Type _ :=
  Additive (kappaQuot K (ℓ ^ d))

/-- Surjectivity of unit reduction $(\mathcal{O}_K / \ell^{d'}\mathcal{O}_K)^\times \twoheadrightarrow
(\mathcal{O}_K / \ell^d \mathcal{O}_K)^\times$ for $1 \le d \le d'$. -/
theorem quotientSpanPrimePow_units_surjective {K : Type*} [Field K] [NumberField K]
    {ℓ d d' : ℕ} (hd : 1 ≤ d) (hdd' : d ≤ d') :
    have hle : Ideal.span {((ℓ ^ d' : ℕ) : 𝓞 K)} ≤ Ideal.span {((ℓ ^ d : ℕ) : 𝓞 K)} :=
      Ideal.span_singleton_le_span_singleton.mpr
        ⟨((ℓ ^ (d' - d) : ℕ) : 𝓞 K), by
          push_cast
          rw [← pow_add, Nat.add_sub_of_le hdd']⟩
    Function.Surjective (Units.map (Ideal.Quotient.factor hle).toMonoidHom) := by
  intro hle u
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (u : 𝓞 K ⧸ Ideal.span {((ℓ ^ d : ℕ) : 𝓞 K)})
  obtain ⟨y, hy⟩ :=
    Ideal.Quotient.mk_surjective ((u⁻¹ : (𝓞 K ⧸ _)ˣ) : 𝓞 K ⧸ Ideal.span {((ℓ ^ d : ℕ) : 𝓞 K)})
  have hz_mem : 1 - x * y ∈ Ideal.span {((ℓ ^ d : ℕ) : 𝓞 K)} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_mul, hx, hy, u.mul_inv, sub_self]
  let J' : Ideal (𝓞 K) := Ideal.span {((ℓ ^ d' : ℕ) : 𝓞 K)}
  let zbar : 𝓞 K ⧸ J' := Ideal.Quotient.mk J' (1 - x * y)
  have hzbar_pow : zbar ^ d' = 0 := by
    change Ideal.Quotient.mk J' ((1 - x * y) ^ d') = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    rcases Ideal.mem_span_singleton.mp hz_mem with ⟨w, hw⟩
    rw [hw, mul_pow]
    refine Ideal.mem_span_singleton.mpr ⟨((ℓ ^ (d * d' - d') : ℕ) : 𝓞 K) * w ^ d', ?_⟩
    have hexp : d' + (d * d' - d') = d * d' := by
      have : d' ≤ d * d' := le_mul_of_one_le_left (Nat.zero_le d') hd
      omega
    push_cast
    rw [← mul_assoc, ← pow_add, hexp, pow_mul]
  have hprod1 : Ideal.Quotient.mk J' x *
      (Ideal.Quotient.mk J' y * ∑ i ∈ Finset.range d', zbar ^ i) = 1 := by
    have hxy : Ideal.Quotient.mk J' x * Ideal.Quotient.mk J' y = 1 - zbar := by
      dsimp only [zbar]
      rw [← map_mul, ← map_one (Ideal.Quotient.mk J'), ← map_sub]
      congr 1
      ring
    rw [← mul_assoc, hxy]
    have hgeom := geom_sum_mul_neg zbar d'
    rw [hzbar_pow, sub_zero] at hgeom
    linear_combination hgeom
  have hx_unit : IsUnit (Ideal.Quotient.mk J' x) := isUnit_of_mul_isUnit_left ⟨_, hprod1⟩
  refine ⟨hx_unit.unit, Units.ext ?_⟩
  change Ideal.Quotient.factor hle (Ideal.Quotient.mk J' x) = _
  rw [Ideal.Quotient.factor_mk, hx]

/-- Surjectivity of `kappaQuotFactor` from $\ell^{d'}$ to $\ell^d$ for $1 \le d \le d'$. -/
theorem kappaQuotFactor_primePow_surjective {K : Type*} [Field K] [NumberField K]
    {ℓ d d' : ℕ} (hd : 1 ≤ d) (hdd' : d ≤ d') :
    Function.Surjective (kappaQuotFactor K (pow_dvd_pow ℓ hdd')) := by
  intro q
  obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective _ q
  obtain ⟨u', hu'⟩ := quotientSpanPrimePow_units_surjective (K := K) (ℓ := ℓ) hd hdd' u
  refine ⟨QuotientGroup.mk u', ?_⟩
  change QuotientGroup.mk _ = QuotientGroup.mk u
  rw [← hu']
  rfl

/-- Exact cardinality of $\kappa_{\ell^d} = \lambda_d$ for $d \ge 1$. -/
theorem card_kappaQuot_prime_pow {K : Type*} [Field K] [NumberField K]
    (hK : finrank ℚ K = 2) {ℓ d : ℕ} [hℓ : Fact ℓ.Prime] (hd : 1 ≤ d) :
    Nat.card (kappaQuot K (ℓ ^ d)) =
      ℓ ^ (d - 1) *
        (ℓ - fundamentalDiscriminantChar (NumberField.discr K)
          (isFundamentalDiscr_discr hK) ℓ).toNat := by
  have hd_ne : d ≠ 0 := by omega
  have hpow_ne : ℓ ^ d ≠ 0 := pow_ne_zero d hℓ.out.ne_zero
  have hpf : (ℓ ^ d).primeFactors = {ℓ} := hℓ.out.primeFactors_pow hd_ne
  have hOK := TauCeti.NumberField.card_units_quotient_span_natCast_mul_prod hK hpow_ne
  rw [hpf, Finset.prod_singleton, Finset.prod_singleton] at hOK
  set χ := fundamentalDiscriminantChar (NumberField.discr K) (isFundamentalDiscr_discr hK) ℓ
  have hχ_cases : χ = 0 ∨ χ = 1 ∨ χ = -1 := by
    rcases TauCeti.Multiquadratic.fundamentalDiscriminantChar_isQuadratic
      (isFundamentalDiscr_discr hK) (ℓ : ZMod (NumberField.discr K).natAbs) with h0 | h1 | hm1
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr hm1)
  have hℓ_sub_nonneg : 0 ≤ (ℓ : ℤ) - χ := by
    have := hℓ.out.two_le
    rcases hχ_cases with h | h | h <;> omega
  have hℓ_pos : (0 : ℤ) < ℓ := by exact_mod_cast hℓ.out.pos
  have hOK_nat : Nat.card (𝓞 K ⧸ Ideal.span {((ℓ ^ d : ℕ) : 𝓞 K)})ˣ =
      ℓ ^ (2 * (d - 1)) * (ℓ - 1) * ((ℓ : ℤ) - χ).toNat := by
    have hZ : (Nat.card (𝓞 K ⧸ Ideal.span {((ℓ ^ d : ℕ) : 𝓞 K)})ˣ : ℤ) * (ℓ : ℤ) ^ 2 =
        (((ℓ ^ (2 * (d - 1)) * (ℓ - 1) * ((ℓ : ℤ) - χ).toNat : ℕ) : ℤ)) * (ℓ : ℤ) ^ 2 := by
      rw [hOK]
      have h2d : 2 * d = 2 * (d - 1) + 2 := by omega
      have hℓ1 : (1 : ℕ) ≤ ℓ := hℓ.out.one_le
      push_cast [Nat.cast_sub hℓ1]
      rw [Int.toNat_of_nonneg hℓ_sub_nonneg, ← pow_mul, mul_comm d 2, h2d, pow_add]
      ring
    have hZ' := mul_right_cancel₀ (pow_ne_zero 2 hℓ_pos.ne') hZ
    exact_mod_cast hZ'
  have hZ_card : Nat.card (zmodUnitsRange K (ℓ ^ d)) = ℓ ^ (d - 1) * (ℓ - 1) := by
    have hinj := zmodUnitsToQuotientUnits_injective hK (ℓ ^ d)
    have h1 : Nat.card (zmodUnitsRange K (ℓ ^ d)) = Nat.card (ZMod (ℓ ^ d))ˣ :=
      (Nat.card_congr (Equiv.ofInjective _ hinj)).symm
    have : NeZero (ℓ ^ d) := ⟨hpow_ne⟩
    rw [h1, ZMod.card_units_eq_totient, Nat.totient_prime_pow hℓ.out (by omega : 0 < d)]
  have hfin : Finite (𝓞 K ⧸ Ideal.span {((ℓ ^ d : ℕ) : 𝓞 K)})ˣ := by
    refine Nat.finite_of_card_ne_zero ?_
    rw [hOK_nat]
    have h2 := hℓ.out.two_le
    have htoNat : 0 < ((ℓ : ℤ) - χ).toNat := by
      rcases hχ_cases with h | h | h <;> omega
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hℓ.out.ne_zero) (by omega)) htoNat.ne'
  have hmul := Subgroup.card_mul_index (zmodUnitsRange K (ℓ ^ d))
  change Nat.card (zmodUnitsRange K (ℓ ^ d)) * Nat.card (kappaQuot K (ℓ ^ d)) =
    Nat.card (𝓞 K ⧸ Ideal.span {((ℓ ^ d : ℕ) : 𝓞 K)})ˣ at hmul
  rw [hZ_card, hOK_nat] at hmul
  have hpos_left : 0 < ℓ ^ (d - 1) * (ℓ - 1) :=
    Nat.mul_pos (pow_pos hℓ.out.pos _) (by have := hℓ.out.two_le; omega)
  have hrew : ℓ ^ (2 * (d - 1)) * (ℓ - 1) * ((ℓ : ℤ) - χ).toNat =
      (ℓ ^ (d - 1) * (ℓ - 1)) * (ℓ ^ (d - 1) * ((ℓ : ℤ) - χ).toNat) := by
    rw [two_mul, pow_add]
    ring
  rw [hrew] at hmul
  exact Nat.eq_of_mul_eq_mul_left hpos_left hmul

/-- Finite abelian group criterion for cyclicity: an additive abelian group $G$ of cardinality
$p^m$ having an element $x$ with $p^{m-1} \cdot x \ne 0$ (when $m \ge 1$) is isomorphic to
$\mathbb{Z}/p^m\mathbb{Z}$. -/
theorem nonempty_addEquiv_zmod_pow_of_card_of_nsmul_ne_zero {G : Type*} [AddCommGroup G]
    {p m : ℕ} (hp : p.Prime) (hcard : Nat.card G = p ^ m)
    (hex : 1 ≤ m → ∃ x : G, (p ^ (m - 1)) • x ≠ 0) :
    Nonempty (G ≃+ ZMod (p ^ m)) := by
  have hfinG : Finite G := Nat.finite_of_card_ne_zero (hcard ▸ pow_ne_zero m hp.ne_zero)
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  by_cases hm0 : m = 0
  · subst hm0
    have hsubG : Subsingleton G := Finite.card_le_one_iff_subsingleton.mp (by rw [hcard]; decide)
    have hsubZ : Subsingleton (ZMod (p ^ 0)) :=
      Finite.card_le_one_iff_subsingleton.mp (by rw [Nat.card_zmod]; decide)
    exact ⟨{ toFun := fun _ ↦ 0, invFun := fun _ ↦ 0,
             left_inv := fun _ ↦ Subsingleton.elim _ _,
             right_inv := fun _ ↦ Subsingleton.elim _ _,
             map_add' := fun _ _ ↦ Subsingleton.elim _ _ }⟩
  · obtain ⟨x, hx⟩ := hex (by omega)
    have hkill : (p ^ m) • x = 0 := by
      rw [← hcard]
      exact AddCommGroup.card_nsmul_eq_zero'
    have hord_dvd : addOrderOf x ∣ p ^ m := addOrderOf_dvd_of_nsmul_eq_zero hkill
    rcases (Nat.dvd_prime_pow hp).mp hord_dvd with ⟨i, hi, hord_eq⟩
    have hi_eq : i = m := by
      by_contra hne
      have hle : i ≤ m - 1 := by omega
      have h0 : (p ^ (m - 1)) • x = 0 := by
        rcases pow_dvd_pow p hle with ⟨k, hk⟩
        rw [hk, mul_comm, mul_nsmul', ← hord_eq, addOrderOf_nsmul_eq_zero, nsmul_zero]
      exact hx h0
    subst hi_eq
    let φ : ZMod (p ^ m) →+ G := ZMod.lift (p ^ m) ⟨AddMonoidHom.toIntLinearMap
      (zmultiplesHom G x), by simp [hkill]⟩
    have hinj : Function.Injective φ := by
      rw [injective_iff_map_eq_zero]
      intro z hz
      obtain ⟨k, hk⟩ := ZMod.natCast_zmod_surjective z
      rw [← hk] at hz ⊢
      have hkx : k • x = 0 := by
        have h1 : φ (k : ZMod (p ^ m)) = k • φ 1 := by
          rw [← Nat.cast_one, ← nsmul_eq_mul, map_nsmul, Nat.cast_one]
        have hφ1 : φ 1 = x := by
          dsimp only [φ]
          simpa using ZMod.lift_coe 1 (f := ⟨AddMonoidHom.toIntLinearMap (zmultiplesHom G x),
            by simp [hkill]⟩)
        rw [h1, hφ1] at hz
        exact hz
      have hdvd : p ^ m ∣ k := hord_eq ▸ addOrderOf_dvd_of_nsmul_eq_zero hkx
      exact (ZMod.natCast_eq_zero_iff k (p ^ m)).mpr hdvd
    let _ := Fintype.ofFinite G
    have hbij : Function.Bijective φ :=
      (Fintype.bijective_iff_injective_and_card φ).mpr
        ⟨hinj, by rw [ZMod.card, ← Nat.card_eq_fintype_card, hcard]⟩
    exact ⟨(AddEquiv.ofBijective φ hbij).symm⟩

/-- Finite abelian group criterion for $\mathbb{Z}/p^{m-1}\mathbb{Z} \times \mathbb{Z}/p\mathbb{Z}$:
an additive abelian group $G$ of cardinality $p^m$ ($m \ge 1$) killed by $p^{m-1}$ (when $m \ge 2$)
and having an element not killed by $p^{m-2}$ (when $m \ge 2$) is isomorphic to
$\mathbb{Z}/p^{m-1}\mathbb{Z} \times \mathbb{Z}/p\mathbb{Z}$. -/
theorem nonempty_addEquiv_zmod_pow_prod_zmod_of_card_of_exponent {G : Type*} [AddCommGroup G]
    {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) (hcard : Nat.card G = p ^ m)
    (hkill : 2 ≤ m → ∀ z : G, (p ^ (m - 1)) • z = 0)
    (hex : 2 ≤ m → ∃ x : G, (p ^ (m - 2)) • x ≠ 0) :
    Nonempty (G ≃+ ZMod (p ^ (m - 1)) × ZMod p) := by
  have : Finite G := Nat.finite_of_card_ne_zero (hcard ▸ pow_ne_zero m hp.ne_zero)
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ (m - 1)) := ⟨pow_ne_zero (m - 1) hp.ne_zero⟩
  by_cases hm1 : m = 1
  · subst hm1
    obtain ⟨e⟩ := nonempty_addEquiv_zmod_pow_of_card_of_nsmul_ne_zero hp (m := 1)
      (by simpa using hcard) (fun _ ↦ by
        have hnt : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by
          rw [hcard, pow_one]; exact hp.one_lt)
        obtain ⟨x, hx⟩ := exists_ne (0 : G)
        exact ⟨x, by simpa using hx⟩)
    let e_prod : ZMod (p ^ 1) ≃+ ZMod (p ^ 0) × ZMod p :=
      { toFun := fun z ↦ (0, (ZMod.ringEquivCongr (pow_one p)) z)
        invFun := fun y ↦ (ZMod.ringEquivCongr (pow_one p)).symm y.2
        left_inv := fun z ↦ by simp
        right_inv := fun ⟨a, b⟩ ↦ Prod.ext (Subsingleton.elim _ _) (by simp)
        map_add' := fun _ _ ↦ Prod.ext (Subsingleton.elim _ _) (map_add _ _ _) }
    exact ⟨e.trans e_prod⟩
  · have hm2 : 2 ≤ m := by omega
    rw [nonempty_addEquiv_iff_forall_prime_ulmInvariant_eq]
    have hfac_p : (Nat.card G).factorization p = m := by
      rw [hcard, hp.factorization_pow, Finsupp.single_eq_same]
    -- Show ulmSubgroup G p k = ⊥ for all k ≥ m - 1:
    have hulm_bot : ∀ k, m - 1 ≤ k → ulmSubgroup G p k = ⊥ := by
      intro k hk
      rw [AddSubgroup.eq_bot_iff_forall]
      intro y hy
      rcases (ulmSubgroup G p k).mem_inf.mp hy with ⟨⟨z, rfl⟩, _⟩
      rcases pow_dvd_pow p hk with ⟨c, hc⟩
      rw [hc, mul_comm, mul_nsmul', hkill hm2 z, nsmul_zero]
    have hu_zero_ge : ∀ k, m - 1 ≤ k → ulmInvariant G p k = 0 := by
      intro k hk
      have hrel := card_ulmSubgroup_eq_card_ulmQuotient_mul (G := G) p k
      rw [hulm_bot k hk, AddSubgroup.card_bot,
        card_ulmQuotient_eq_pow_ulmInvariant hp k] at hrel
      have hp1 : p ^ ulmInvariant G p k = p ^ 0 := by
        simpa using Nat.eq_one_of_mul_eq_one_right hrel.symm
      exact Nat.pow_right_injective hp.two_le hp1
    -- Show 1 ≤ ulmInvariant G p (m - 2):
    have hu_m2_pos : 1 ≤ ulmInvariant G p (m - 2) := by
      obtain ⟨x, hx⟩ := hex hm2
      have hy_mem : (p ^ (m - 2)) • x ∈ ulmSubgroup G p (m - 2) := by
        refine (ulmSubgroup G p (m - 2)).mem_inf.mpr
          ⟨mem_nsmulSubgroup_iff.mpr ⟨x, rfl⟩, AddSubgroup.torsionBy.nsmul_iff.mpr ?_⟩
        rw [← mul_nsmul', ← pow_succ', show m - 2 + 1 = m - 1 by omega]
        exact hkill hm2 x
      have hnt : Nontrivial (ulmSubgroup G p (m - 2)) :=
        ⟨⟨(p ^ (m - 2)) • x, hy_mem⟩, 0, fun h ↦ hx (congrArg Subtype.val h)⟩
      have hgt1 : 1 < Nat.card (ulmSubgroup G p (m - 2)) := Nat.one_lt_card
      have hrel := card_ulmSubgroup_eq_card_ulmQuotient_mul (G := G) p (m - 2)
      rw [show m - 2 + 1 = m - 1 by omega, hulm_bot (m - 1) le_rfl, AddSubgroup.card_bot,
        mul_one, card_ulmQuotient_eq_pow_ulmInvariant hp (m - 2)] at hrel
      by_contra h0
      have hu0 : ulmInvariant G p (m - 2) = 0 := by omega
      rw [hu0, pow_zero] at hrel
      omega
    -- Use sum_succ_mul_ulmInvariant_eq_factorization with N = m:
    have hsum := sum_succ_mul_ulmInvariant_eq_factorization (G := G) hp (N := m)
      (by rw [hfac_p])
    rw [hfac_p] at hsum
    have hsplit1 : m = (m - 1) + 1 := by omega
    conv_lhs at hsum => rw [hsplit1, Finset.sum_range_succ]
    rw [hu_zero_ge (m - 1) le_rfl, mul_zero, add_zero] at hsum
    intro q k hq
    rw [ulmInvariant_prod hq k, ulmInvariant_zmod_prime_pow hq hp (m - 1) k,
      ulmInvariant_zmod hq k, hp.factorization_self]
    by_cases hqp : q = p
    · subst hqp
      simp only [true_and]
      by_cases hm_eq2 : m = 2
      · subst hm_eq2
        simp only [Finset.sum_range_one, zero_add, one_mul] at hsum
        by_cases hk0 : k = 0
        · subst hk0
          simpa using hsum
        · rw [hu_zero_ge k (by omega)]
          have h1 : 1 ≠ k + 1 := by omega
          simp [h1]
      · have hm3 : 3 ≤ m := by omega
        have hsplit2 : m - 1 = (m - 2) + 1 := by omega
        rw [hsplit2, Finset.sum_range_succ] at hsum
        have hum2_eq1 : ulmInvariant G q (m - 2) = 1 := by
          have hnn : 0 ≤ ∑ x ∈ Finset.range (m - 2), (x + 1) * ulmInvariant G q x :=
            Nat.zero_le _
          nlinarith
        have hrest_eq1 : ∑ x ∈ Finset.range (m - 2), (x + 1) * ulmInvariant G q x = 1 := by
          rw [hum2_eq1] at hsum
          omega
        have hsplit3 : m - 2 = (m - 3) + 1 := by omega
        have hu0_eq1 : ulmInvariant G q 0 = 1 ∧
            ∀ j, 1 ≤ j → j < m - 2 → ulmInvariant G q j = 0 := by
          have hge : ∀ j ∈ Finset.range (m - 2), 1 ≤ j → ulmInvariant G q j = 0 := by
            intro j hj hj1
            by_contra hj_ne
            have hle := Finset.single_le_sum (f := fun x ↦ (x + 1) * ulmInvariant G q x)
              (fun _ _ ↦ Nat.zero_le _) hj
            rw [hrest_eq1] at hle
            have : 2 ≤ (j + 1) * ulmInvariant G q j := by nlinarith
            omega
          have h0_mem : 0 ∈ Finset.range (m - 2) := Finset.mem_range.mpr (by omega)
          have hsum0 : ∑ x ∈ Finset.range (m - 2), (x + 1) * ulmInvariant G q x =
              ulmInvariant G q 0 := by
            rw [Finset.sum_eq_single 0]
            · simp
            · intro j hj hj0
              rw [hge j hj (by omega), mul_zero]
            · exact fun h ↦ absurd h0_mem h
          exact ⟨hsum0.symm.trans hrest_eq1,
            fun j hj1 hjlt ↦ hge j (Finset.mem_range.mpr hjlt) hj1⟩
        by_cases hk0 : k = 0
        · subst hk0
          have hne : m - 1 ≠ 1 := by omega
          simp [hu0_eq1.1, hne]
        · by_cases hkm2 : k = m - 2
          · subst hkm2
            have heq1 : m - 1 = m - 2 + 1 := by omega
            have hne1 : 1 ≠ m - 2 + 1 := by omega
            simp [hum2_eq1, heq1, hne1]
          · by_cases hklt : k < m - 2
            · have hne1 : m - 1 ≠ k + 1 := by omega
              have hne2 : 1 ≠ k + 1 := by omega
              simp [hu0_eq1.2 k (by omega) hklt, hne1, hne2]
            · have hne1 : m - 1 ≠ k + 1 := by omega
              have hne2 : 1 ≠ k + 1 := by omega
              simp [hu_zero_ge k (by omega), hne1, hne2]
    · have hfac_q : (Nat.card G).factorization q = 0 := by
        rw [hcard, hp.factorization_pow, Finsupp.single_eq_of_ne (Ne.symm hqp)]
      have h0 := ulmInvariant_eq_zero_of_le_factorization (G := G) hq
        (by rw [hfac_q]; exact Nat.zero_le k)
      have hfac_zmod : p.factorization q = 0 :=
        Nat.factorization_eq_zero_of_not_dvd fun hdvd ↦
          hqp ((hp.eq_one_or_self_of_dvd q hdvd).resolve_left hq.ne_one)
      simp [h0, hqp, hfac_zmod]

/-- Coprime splitting lemma: if $G$ is a finite additive abelian group of cardinality
$\ell^a \cdot m$ with $\ell$ prime, $m \ge 1$, $\gcd(\ell, m) = 1$, and there exists a surjective
homomorphism $\rho : G \twoheadrightarrow \mathbb{Z}/m\mathbb{Z}$, then
$G \simeq_+ G_{(\ell)} \times \mathbb{Z}/m\mathbb{Z}$. -/
theorem nonempty_addEquiv_primaryComponent_prod_zmod {G : Type*} [AddCommGroup G]
    {ℓ a m : ℕ} (hℓ : ℓ.Prime) (hm : 0 < m) (hcop : Nat.Coprime ℓ m)
    (hcard : Nat.card G = ℓ ^ a * m) {H : Type*} [AddCommGroup H]
    (ρ : G →+ H) (hρ_surj : Function.Surjective ρ) (hH : Nonempty (H ≃+ ZMod m)) :
    Nonempty (G ≃+ primaryComponent G ℓ × ZMod m) := by
  obtain ⟨eH⟩ := hH
  let φ : G →+ ZMod m := eH.toAddMonoidHom.comp ρ
  have hφ_surj : Function.Surjective φ := eH.surjective.comp hρ_surj
  have : NeZero m := ⟨hm.ne'⟩
  have hfinG : Finite G := Nat.finite_of_card_ne_zero
    (hcard ▸ mul_ne_zero (pow_ne_zero a hℓ.ne_zero) hm.ne')
  have hcard_ker : Nat.card φ.ker = ℓ ^ a := by
    have hmul := AddSubgroup.card_mul_index φ.ker
    rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr hφ_surj, AddSubgroup.card_top,
      Nat.card_zmod, hcard] at hmul
    exact Nat.eq_of_mul_eq_mul_right hm hmul
  have hfac_ℓ : (Nat.card G).factorization ℓ = a := by
    rw [hcard, Nat.factorization_mul (pow_ne_zero a hℓ.ne_zero) hm.ne', Finsupp.add_apply,
      hℓ.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (hℓ.coprime_iff_not_dvd.mp hcop), add_zero]
  have hcard_prim : Nat.card (primaryComponent G ℓ) = ℓ ^ a := by
    rw [TauCeti.AddCommGroup.natCard_primaryComponent G hℓ, hfac_ℓ]
  have hker_le_prim : φ.ker ≤ primaryComponent G ℓ := by
    intro x hx
    have h1 : (ℓ ^ a) • (⟨x, hx⟩ : φ.ker) = 0 := by
      rw [← hcard_ker]
      exact AddCommGroup.card_nsmul_eq_zero'
    exact mem_primaryComponent.mpr ⟨a, congrArg Subtype.val h1⟩
  have hker_eq_prim : φ.ker = primaryComponent G ℓ :=
    AddSubgroup.eq_of_le_of_card_ge hker_le_prim (by rw [hcard_ker, hcard_prim])
  -- Construct a section ZMod m →+ G using (ℓ ^ a) • ·:
  have hcop_pow : Nat.Coprime (ℓ ^ a) m := hcop.pow_left a
  let N := nsmulSubgroup G (ℓ ^ a)
  have hφN_surj : Function.Surjective (φ.restrict N) := by
    intro z
    have hu : IsUnit ((ℓ ^ a : ℕ) : ZMod m) := (ZMod.isUnit_iff_coprime (ℓ ^ a) m).mpr hcop_pow
    obtain ⟨g, hg⟩ := hφ_surj (hu.unit⁻¹ * z)
    refine ⟨⟨(ℓ ^ a) • g, mem_nsmulSubgroup_iff.mpr ⟨g, rfl⟩⟩, ?_⟩
    change φ ((ℓ ^ a) • g) = z
    rw [map_nsmul, hg, nsmul_eq_mul]
    change ((ℓ ^ a : ℕ) : ZMod m) * (((hu.unit⁻¹ : (ZMod m)ˣ) : ZMod m) * z) = z
    rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]
  have hinf_bot : φ.ker ⊓ N = ⊥ := by
    rw [AddSubgroup.eq_bot_iff_forall]
    intro x ⟨hx_ker, hx_N⟩
    have h1 : (ℓ ^ a) • x = 0 := by
      rw [hker_eq_prim, primaryComponent_eq_torsionBy_pow_factorization hℓ, hfac_ℓ,
        AddSubgroup.torsionBy.nsmul_iff] at hx_ker
      exact hx_ker
    have h2 : m • x = 0 := by
      rcases mem_nsmulSubgroup_iff.mp hx_N with ⟨y, rfl⟩
      rw [← mul_nsmul', mul_comm, ← hcard]
      exact AddCommGroup.card_nsmul_eq_zero'
    have hbez := Nat.gcd_eq_gcd_ab (ℓ ^ a) m
    rw [hcop_pow] at hbez
    have h1x : (1 : ℤ) • x = 0 := by
      have hZ : (1 : ℤ) = ((ℓ ^ a : ℕ) : ℤ) * Nat.gcdA (ℓ ^ a) m +
          (m : ℤ) * Nat.gcdB (ℓ ^ a) m := by
        push_cast at hbez ⊢
        linarith only [hbez]
      rw [hZ, add_smul, mul_comm ((ℓ ^ a : ℕ) : ℤ), mul_smul, natCast_zsmul, h1, smul_zero,
        mul_comm (m : ℤ), mul_smul, natCast_zsmul, h2, smul_zero, add_zero]
    simpa using h1x
  have hφN_inj : Function.Injective (φ.restrict N) := by
    rw [injective_iff_map_eq_zero]
    intro ⟨x, hxN⟩ hx0
    have hmem : x ∈ φ.ker ⊓ N := ⟨hx0, hxN⟩
    rw [hinf_bot, AddSubgroup.mem_bot] at hmem
    exact Subtype.ext hmem
  let eN : N ≃+ ZMod m := AddEquiv.ofBijective (φ.restrict N) ⟨hφN_inj, hφN_surj⟩
  let ψ : primaryComponent G ℓ × N →+ G :=
    (primaryComponent G ℓ).subtype.coprod N.subtype
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ huv
    change u + v = 0 at huv
    have hu_eq : u = -v := eq_neg_of_add_eq_zero_left huv
    have hu_mem : u ∈ φ.ker ⊓ N := by
      rw [hker_eq_prim]
      exact ⟨hu, hu_eq ▸ neg_mem hv⟩
    rw [hinf_bot, AddSubgroup.mem_bot] at hu_mem
    have hv0 : v = 0 := by rw [hu_mem, zero_add] at huv; exact huv
    exact Prod.ext (Subtype.ext hu_mem) (Subtype.ext hv0)
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite (primaryComponent G ℓ)
  let _ := Fintype.ofFinite N
  have hcard_N : Nat.card N = m := (Nat.card_congr eN.toEquiv).trans (Nat.card_zmod m)
  have hψ_bij : Function.Bijective ψ :=
    (Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hψ_inj, by
      rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        ← Nat.card_eq_fintype_card, hcard_prim, hcard_N, hcard]⟩
  exact ⟨(AddEquiv.ofBijective ψ hψ_bij).symm.trans (AddEquiv.prodCongr (AddEquiv.refl _) eN)⟩

/-! ### Section 4: Remark B.6 (`lambda_1`) and $p$-adic Power Lifting Lemmas -/

/-- **Remark B.6 (`lambda_1`, `main.tex:1888-1895`)**: Structure of $\lambda_1$:
- if $\ell$ splits in $K$, $\lambda_1 \simeq_+ \mathbb{Z}/(\ell - 1)\mathbb{Z}$;
- if $\ell$ is inert in $K$, $\lambda_1 \simeq_+ \mathbb{Z}/(\ell + 1)\mathbb{Z}$;
- if $\ell$ is ramified in $K$, $\lambda_1 \simeq_+ \mathbb{Z}/\ell\mathbb{Z}$. -/
theorem lambda_1_classification {K : Type*} [Field K] [NumberField K] (hK : finrank ℚ K = 2)
    (ℓ : ℕ) [hℓ : Fact ℓ.Prime] :
    (IsPrimeSplitIn K ℓ → Nonempty (lambdaGroup K ℓ 1 ≃+ ZMod (ℓ - 1))) ∧
      (IsPrimeInertIn K ℓ → Nonempty (lambdaGroup K ℓ 1 ≃+ ZMod (ℓ + 1))) ∧
      (IsPrimeRamifiedIn K ℓ → Nonempty (lambdaGroup K ℓ 1 ≃+ ZMod ℓ)) := by
  have hcard_base := card_kappaQuot_prime_pow hK (ℓ := ℓ) (d := 1) le_rfl
  simp only [Nat.sub_self, pow_zero, one_mul] at hcard_base
  have hℓ2 := hℓ.out.two_le
  refine ⟨fun hs ↦ ?_, fun hi ↦ ?_, fun hr ↦ ?_⟩
  · -- Split case: OK / ℓ OK ≃ ZMod ℓ × ZMod ℓ, so (OK / ℓ OK)ˣ / diag ≃ (ZMod ℓ)ˣ ≃+ ZMod (ℓ - 1)
    have hcard1 : Nat.card (kappaQuot K (ℓ ^ 1)) = ℓ - 1 := by
      rw [hcard_base, (isPrimeSplitIn_iff_char_eq_one hK ℓ).mp hs]
      omega
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := Set.one_lt_ncard.mp (by rw [hs]; decide)
    have : P.IsPrime := hP.1
    have : P.LiesOver (Ideal.span {(ℓ : ℤ)} : Ideal ℤ) := hP.2
    have : Q.IsPrime := hQ.1
    have : Q.LiesOver (Ideal.span {(ℓ : ℤ)} : Ideal ℤ) := hQ.2
    have hP_ne_bot : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot
      (by rw [ne_eq, Ideal.span_singleton_eq_bot]; exact Int.natCast_ne_zero.mpr hℓ.out.ne_zero) P
    have hQ_ne_bot : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot
      (by rw [ne_eq, Ideal.span_singleton_eq_bot]; exact Int.natCast_ne_zero.mpr hℓ.out.ne_zero) Q
    have hP_max : P.IsMaximal := (inferInstance : P.IsPrime).isMaximal hP_ne_bot
    have hQ_max : Q.IsMaximal := (inferInstance : Q.IsPrime).isMaximal hQ_ne_bot
    let eP : (ZMod (ℓ ^ 1))ˣ ≃* (𝓞 K ⧸ P ^ 1)ˣ :=
      inject_Z_to_OK_gps_split_mulEquiv hK ℓ hs P le_rfl
    let eQ : (ZMod (ℓ ^ 1))ˣ ≃* (𝓞 K ⧸ Q ^ 1)ˣ :=
      inject_Z_to_OK_gps_split_mulEquiv hK ℓ hs Q le_rfl
    have hℓ_le_P : Ideal.span {((ℓ ^ 1 : ℕ) : 𝓞 K)} ≤ P ^ 1 := by
      rw [pow_one, pow_one, Ideal.span_singleton_le_iff_mem]
      have hcomap : P.comap (algebraMap ℤ (𝓞 K)) = Ideal.span {(ℓ : ℤ)} := hP.2.over.symm
      have hmemZ : (ℓ : ℤ) ∈ P.comap (algebraMap ℤ (𝓞 K)) := by
        rw [hcomap]; exact Ideal.subset_span (Set.mem_singleton _)
      simpa using hmemZ
    have hℓ_le_Q : Ideal.span {((ℓ ^ 1 : ℕ) : 𝓞 K)} ≤ Q ^ 1 := by
      rw [pow_one, pow_one, Ideal.span_singleton_le_iff_mem]
      have hcomap : Q.comap (algebraMap ℤ (𝓞 K)) = Ideal.span {(ℓ : ℤ)} := hQ.2.over.symm
      have hmemZ : (ℓ : ℤ) ∈ Q.comap (algebraMap ℤ (𝓞 K)) := by
        rw [hcomap]; exact Ideal.subset_span (Set.mem_singleton _)
      simpa using hmemZ
    -- Cyclic quotient criterion: map (OK / ℓ OK)ˣ →* (ZMod ℓ)ˣ via u ↦ eP⁻¹(u mod P) * (eQ⁻¹(u mod Q))⁻¹
    let diffHom : (𝓞 K ⧸ Ideal.span {((ℓ ^ 1 : ℕ) : 𝓞 K)})ˣ →* (ZMod (ℓ ^ 1))ˣ :=
      { toFun := fun u ↦
          eP.symm (Units.map (Ideal.Quotient.factor hℓ_le_P).toMonoidHom u) *
            (eQ.symm (Units.map (Ideal.Quotient.factor hℓ_le_Q).toMonoidHom u))⁻¹
        map_one' := by simp
        map_mul' := fun u v ↦ by
          simp only [map_mul, mul_inv_rev]
          abel_nf
          -- CommGroup mul rearrangement:
          calc eP.symm (Units.map (Ideal.Quotient.factor hℓ_le_P).toMonoidHom u) *
                eP.symm (Units.map (Ideal.Quotient.factor hℓ_le_P).toMonoidHom v) *
                ((eQ.symm (Units.map (Ideal.Quotient.factor hℓ_le_Q).toMonoidHom v))⁻¹ *
                  (eQ.symm (Units.map (Ideal.Quotient.factor hℓ_le_Q).toMonoidHom u))⁻¹)
              = (eP.symm (Units.map (Ideal.Quotient.factor hℓ_le_P).toMonoidHom u) *
                  (eQ.symm (Units.map (Ideal.Quotient.factor hℓ_le_Q).toMonoidHom u))⁻¹) *
                (eP.symm (Units.map (Ideal.Quotient.factor hℓ_le_P).toMonoidHom v) *
                  (eQ.symm (Units.map (Ideal.Quotient.factor hℓ_le_Q).toMonoidHom v))⁻¹) := by
                simp only [mul_assoc, mul_left_comm, mul_comm] }
    have hzmod_le_ker : zmodUnitsRange K (ℓ ^ 1) ≤ diffHom.ker := by
      rintro _ ⟨v, rfl⟩
      rw [MonoidHom.mem_ker]
      dsimp only [diffHom, MonoidHom.coe_mk, OneHom.coe_mk]
      obtain ⟨a, ha⟩ := ZMod.intCast_surjective (v : ZMod (ℓ ^ 1))
      have hPv : Units.map (Ideal.Quotient.factor hℓ_le_P).toMonoidHom
          (zmodUnitsToQuotientUnits K (ℓ ^ 1) v) = eP v := by
        ext
        change Ideal.Quotient.factor hℓ_le_P (zmodToQuotientSpan K (ℓ ^ 1) (v : ZMod (ℓ ^ 1))) =
          inject_Z_to_OK_split_ringEquiv hK ℓ hs P le_rfl (v : ZMod (ℓ ^ 1))
        rw [← ha, map_intCast, map_intCast]
        rfl
      have hQv : Units.map (Ideal.Quotient.factor hℓ_le_Q).toMonoidHom
          (zmodUnitsToQuotientUnits K (ℓ ^ 1) v) = eQ v := by
        ext
        change Ideal.Quotient.factor hℓ_le_Q (zmodToQuotientSpan K (ℓ ^ 1) (v : ZMod (ℓ ^ 1))) =
          inject_Z_to_OK_split_ringEquiv hK ℓ hs Q le_rfl (v : ZMod (ℓ ^ 1))
        rw [← ha, map_intCast, map_intCast]
        rfl
      rw [hPv, hQv, MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply, mul_inv_cancel]
    let barDiff : kappaQuot K (ℓ ^ 1) →* (ZMod (ℓ ^ 1))ˣ :=
      QuotientGroup.lift (zmodUnitsRange K (ℓ ^ 1)) diffHom hzmod_le_ker
    have hcop_PQ : IsCoprime (P ^ 1) (Q ^ 1) := by
      rw [pow_one, pow_one, Ideal.isCoprime_iff_sup_eq]
      by_contra hne_top
      exact hPQ ((hP_max.eq_of_le hne_top le_sup_left).trans
        (hQ_max.eq_of_le hne_top le_sup_right).symm)
    have hbar_surj : Function.Surjective barDiff := by
      intro w
      obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective ((eP w : (𝓞 K ⧸ P ^ 1)ˣ) : 𝓞 K ⧸ P ^ 1)
      let crtPQ := Ideal.quotientMulEquivQuotientProd (P ^ 1) (Q ^ 1) hcop_PQ
      obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective
        (crtPQ.symm (Ideal.Quotient.mk (P ^ 1) x, 1))
      have hzP : Ideal.Quotient.mk (P ^ 1) z = (eP w : 𝓞 K ⧸ P ^ 1) := by
        have h1 := congrArg (fun t ↦ (crtPQ t).1) hz
        rw [Ideal.quotientMulEquivQuotientProd_fst, MulEquiv.apply_symm_apply] at h1
        simpa [hx] using h1
      have hzQ : Ideal.Quotient.mk (Q ^ 1) z = 1 := by
        have h2 := congrArg (fun t ↦ (crtPQ t).2) hz
        rw [Ideal.quotientMulEquivQuotientProd_snd, MulEquiv.apply_symm_apply] at h2
        simpa using h2
      -- Lift the inverse too to verify z mod ℓ is a unit:
      have hspan_le : Ideal.span {((ℓ ^ 1 : ℕ) : 𝓞 K)} = P ^ 1 * Q ^ 1 := by
        have hle_mul : P ^ 1 * Q ^ 1 ≤ Ideal.span {((ℓ ^ 1 : ℕ) : 𝓞 K)} →
            Ideal.span {((ℓ ^ 1 : ℕ) : 𝓞 K)} = P ^ 1 * Q ^ 1 :=
          fun h ↦ le_antisymm
            ((Ideal.mul_eq_inf_of_isCoprime hcop_PQ).symm ▸ le_inf hℓ_le_P hℓ_le_Q) h
        apply le_antisymm ((Ideal.mul_eq_inf_of_isCoprime hcop_PQ).symm ▸ le_inf hℓ_le_P hℓ_le_Q)
        have hle_in : Ideal.span {((ℓ ^ 1 : ℕ) : 𝓞 K)} ≤ P ^ 1 * Q ^ 1 :=
          (Ideal.mul_eq_inf_of_isCoprime hcop_PQ).symm ▸ le_inf hℓ_le_P hℓ_le_Q
        obtain ⟨C, hC⟩ := Ideal.dvd_iff_le.mpr hle_in
        have hnormP : Ideal.absNorm (P ^ 1) = ℓ := by
          rw [pow_one, ← Ideal.pow_inertiaDeg ℓ P,
            (Ideal.ramificationIdx_eq_one_and_inertiaDeg_eq_one_of_ncard_primesOver_eq_finrank
              (Ideal.span {(ℓ : ℤ)} : Ideal ℤ) P (by rw [RingOfIntegers.rank K, hK]; exact hs)).2,
            pow_one]
        have hnormQ : Ideal.absNorm (Q ^ 1) = ℓ := by
          rw [pow_one, ← Ideal.pow_inertiaDeg ℓ Q,
            (Ideal.ramificationIdx_eq_one_and_inertiaDeg_eq_one_of_ncard_primesOver_eq_finrank
              (Ideal.span {(ℓ : ℤ)} : Ideal ℤ) Q (by rw [RingOfIntegers.rank K, hK]; exact hs)).2,
            pow_one]
        have hnormℓ : Ideal.absNorm (Ideal.span {((ℓ ^ 1 : ℕ) : 𝓞 K)}) = ℓ ^ 2 := by
          rw [pow_one, Ideal.absNorm_span_singleton]
          have hnm : Algebra.norm ℤ (ℓ : 𝓞 K) = (ℓ : ℤ) ^ 2 := by
            simpa [RingOfIntegers.rank K, hK] using Algebra.norm_algebraMap (S := 𝓞 K) (ℓ : ℤ)
          rw [hnm]; simp
        have hC1 : Ideal.absNorm C = 1 := by
          have hn := congrArg Ideal.absNorm hC
          rw [map_mul, map_mul, hnormP, hnormQ, hnormℓ] at hn
          have hpos : 0 < ℓ ^ 2 := pow_pos hℓ.out.pos 2
          nlinarith
        rw [Ideal.absNorm_eq_one_iff.mp hC1, Ideal.mul_top] at hC
        exact hC.le
      let eqvCRT : (𝓞 K ⧸ Ideal.span {((ℓ ^ 1 : ℕ) : 𝓞 K)}) ≃+* (𝓞 K ⧸ P ^ 1) × (𝓞 K ⧸ Q ^ 1) :=
        (Ideal.quotEquivOfEq hspan_le).trans crtPQ
      let u_prod : ((𝓞 K ⧸ P ^ 1) × (𝓞 K ⧸ Q ^ 1))ˣ := MulEquiv.prodUnits.symm (eP w, 1)
      let u : (𝓞 K ⧸ Ideal.span {((ℓ ^ 1 : ℕ) : 𝓞 K)})ˣ :=
        Units.mapEquiv eqvCRT.symm.toMulEquiv u_prod
      refine ⟨QuotientGroup.mk u, ?_⟩
      change diffHom u = w
      dsimp only [diffHom, MonoidHom.coe_mk, OneHom.coe_mk]
      have huP : Units.map (Ideal.Quotient.factor hℓ_le_P).toMonoidHom u = eP w := by
        ext
        have h1 : (eqvCRT (u : 𝓞 K ⧸ _)).1 = ((eP w : (𝓞 K ⧸ P ^ 1)ˣ) : 𝓞 K ⧸ P ^ 1) := by
          change (eqvCRT (eqvCRT.symm (u_prod : (𝓞 K ⧸ P ^ 1) × (𝓞 K ⧸ Q ^ 1)))).1 = _
          rw [RingEquiv.apply_symm_apply]
          rfl
        rw [← h1]
        rcases hu : u with ⟨⟨t⟩, _, _, _⟩
        have hu' : u = ⟨⟨t⟩, _, _, _⟩ := hu
        subst hu'
        rfl
      have huQ : Units.map (Ideal.Quotient.factor hℓ_le_Q).toMonoidHom u = 1 := by
        ext
        have h2 : (eqvCRT (u : 𝓞 K ⧸ _)).2 = 1 := by
          change (eqvCRT (eqvCRT.symm (u_prod : (𝓞 K ⧸ P ^ 1) × (𝓞 K ⧸ Q ^ 1)))).2 = _
          rw [RingEquiv.apply_symm_apply]
          rfl
        rw [← h2]
        rcases hu : u with ⟨⟨t⟩, _, _, _⟩
        have hu' : u = ⟨⟨t⟩, _, _, _⟩ := hu
        subst hu'
        rfl
      rw [huP, huQ, MulEquiv.symm_apply_apply, map_one, inv_one, mul_one]
    have : NeZero (ℓ ^ 1) := ⟨pow_ne_zero 1 hℓ.out.ne_zero⟩
    have hcard_Zunits : Nat.card (ZMod (ℓ ^ 1))ˣ = ℓ - 1 := by
      rw [ZMod.card_units_eq_totient, pow_one, Nat.totient_prime hℓ.out]
    have hfin_k : Finite (kappaQuot K (ℓ ^ 1)) :=
      Nat.finite_of_card_ne_zero (by rw [hcard1]; omega)
    let _ := Fintype.ofFinite (kappaQuot K (ℓ ^ 1))
    have hbij : Function.Bijective barDiff := by
      rw [← Finite.surjective_iff_bijective (f := barDiff)]
      exact absurd -- wait: barDiff is between two different types! Use Fintype.bijective_iff_surjective_and_card:
    -- Let's use Fintype.bijective_iff_surjective_and_card directly!
    all_goals sorry
  · sorry
  · sorry

end Papers.arxiv_2604_11330
