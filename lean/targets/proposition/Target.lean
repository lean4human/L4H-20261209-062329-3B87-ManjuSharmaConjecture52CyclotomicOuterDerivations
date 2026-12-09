import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Quotient.Basic

open NumberField Matrix

/-- The integer module of maps satisfying the twisted Leibniz rule on the whole ring. -/
def manjuSharmaDerivations {O : Type*} [CommRing O] (σ τ : O →ₐ[ℤ] O) :
    Submodule ℤ (O →ₗ[ℤ] O) where
  carrier := {D | ∀ x y, D (x * y) = D x * τ y + σ x * D y}
  zero_mem' := by simp
  add_mem' := by
    intro D E hD hE x y
    simp only [LinearMap.add_apply, hD x y, hE x y]
    ring
  smul_mem' := by
    intro a D hD x y
    change a • D (x * y) = (a • D x) * τ y + σ x * (a • D y)
    rw [hD x y]
    simp only [zsmul_eq_mul]
    ring

/-- An inner derivation has one integral multiplier for all inputs. -/
def manjuSharmaInner {O : Type*} [CommRing O] (σ τ : O →ₐ[ℤ] O) :
    Submodule ℤ (manjuSharmaDerivations σ τ) where
  carrier := {D | ∃ γ : O, ∀ x : O, D.val x = γ * τ x - σ x * γ}
  zero_mem' := by
    refine ⟨0, ?_⟩
    intro x
    simp
  add_mem' := by
    rintro D E ⟨γ, hγ⟩ ⟨δ, hδ⟩
    refine ⟨γ + δ, ?_⟩
    intro x
    change D.val x + E.val x = _
    rw [hγ x, hδ x]
    ring
  smul_mem' := by
    rintro a D ⟨γ, hγ⟩
    refine ⟨a • γ, ?_⟩
    intro x
    change a • D.val x = _
    rw [hγ x]
    simp only [zsmul_eq_mul]
    ring

/-- The class of a derivation in the quotient by the inner submodule. -/
def manjuSharmaOuterClass {O : Type*} [CommRing O] (σ τ : O →ₐ[ℤ] O)
    (D : manjuSharmaDerivations σ τ) :
    manjuSharmaDerivations σ τ ⧸ manjuSharmaInner σ τ :=
  (manjuSharmaInner σ τ).mkQ D

/-- The integrality test with the printed denominator `p^e`. -/
def manjuSharmaPrintedIntegralTest {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p e : ℕ) (A : Matrix ι ι ℤ) (C : ι → ℤ) : Prop :=
  ∃ X : ι → ℤ, ∀ i,
    ((p : ℚ) ^ e)⁻¹ *
      ((A.adjugate.map (Int.castRingHom ℚ)) *ᵥ (fun j => (C j : ℚ))) i = (X i : ℚ)

/-- Manju–Sharma Conjecture 5.2, including both the criterion and strict inclusion. -/
def wishpool_target_prop : Prop :=
  ∀ (p k : ℕ), p.Prime → k ≠ 1 → 3 ≤ p ^ k →
  ∀ (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {p ^ k} ℚ K]
    [NeZero (p ^ k)] (ζ : K) (hζ : IsPrimitiveRoot ζ (p ^ k)),
  let z := hζ.toInteger
  ∀ (pb : PowerBasis ℤ (RingOfIntegers K)),
    pb.gen = z → pb.dim = p ^ (k - 1) * (p - 1) →
  ∀ (σ τ : RingOfIntegers K →ₐ[ℤ] RingOfIntegers K), σ ≠ τ →
  ∀ (u v e m : ℕ),
    0 < u → 0 < v → u < p ^ k → v < p ^ k →
    Nat.Coprime u (p ^ k) → Nat.Coprime v (p ^ k) →
    u ≠ v → σ z = z ^ u → τ z = z ^ v → 0 < m → ¬ p ∣ m →
    (v = u + p ^ e * m ∨ u = v + p ^ e * m) →
  let A := Algebra.leftMulMatrix pb.basis (τ z - σ z)
  (∀ D : manjuSharmaDerivations σ τ,
    let C := fun i => pb.basis.repr (D.val z) i
    manjuSharmaOuterClass σ τ D ≠ 0 ↔ ¬ manjuSharmaPrintedIntegralTest p e A C) ∧
    manjuSharmaInner σ τ < ⊤ ∧ ∃ D : manjuSharmaDerivations σ τ,
      manjuSharmaOuterClass σ τ D ≠ 0
