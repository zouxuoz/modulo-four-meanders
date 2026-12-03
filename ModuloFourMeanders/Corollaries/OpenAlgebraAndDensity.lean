import Mathlib.RingTheory.PowerSeries.Basic
import ModuloFourMeanders.Core.Defs
import ModuloFourMeanders.Mod4.OpenClosedForm
import ModuloFourMeanders.Corollaries.FormulaAlgebra
import ModuloFourMeanders.Corollaries.QuarticAndDensity
import ModuloFourMeanders.Corollaries.OpenAlgebra

/-!
# Physical Open-Meander Generating Series, Minimal Octic, 2-Kernels, and Cubic Density

Connects the algebraic, irreducibility, 2-kernel, and `Θ((log X)^3)` support-bound theorems of
`Corollaries.OpenAlgebra` directly to the physical combinatorial open-meander count
`openMeanderCount` via `Mod4.OpenClosedForm`.
-/

namespace ModuloFourMeanders

open PowerSeries

/-- The modulo-4 sequence of open meander counts (`0` at index `0`). -/
def openMod4Seq (n : ℕ) : ℕ := openMeanderCount n % 4

/-- `openMod4Formula n < 4` for all `n`. -/
theorem openMod4Formula_lt_four (n : ℕ) : openMod4Formula n < 4 := by
  unfold openMod4Formula
  split_ifs
  · omega
  · exact closedMod4Formula_lt_four _
  · dsimp only
    split_ifs
    · omega
    · exact Nat.mod_lt _ (by decide)
  · dsimp only
    cases isPowTwo (n / 4) <;>
      cases ((decide (oddPart (n / 4) = 1 ∧ n / 4 ≠ 2) ^^
        (decide (oddPart (n / 4) % 4 = 1) && mersenneOddPart (oddPart (n / 4) / 4))) ^^
        (decide (oddPart (n / 4) = n / 4 ∧ 3 ≤ oddPart (n / 4)) &&
          isPowTwo (oddPart (n / 4) + 1))) <;> decide

/-- Pointwise equality `openMod4Seq = openMod4Formula`. -/
theorem openMod4Seq_eq_formula : openMod4Seq = openMod4Formula := by
  funext n
  have h := openMeanderCount_mod_four n
  rw [Nat.ModEq] at h
  simp only [openMod4Seq, h, Nat.mod_eq_of_lt (openMod4Formula_lt_four n)]

/-- The physical low-bit series of `Open(N) mod 4` in `𝔽₂⟦x⟧`. -/
noncomputable def openLowSeries : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n => ((openMod4Seq n % 2 : ℕ) : ZMod 2)

/-- The physical high-bit series `H(x)` of `Open(N) mod 4` in `𝔽₂⟦x⟧`. -/
noncomputable def openHighSeries : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n => ((openMod4Seq n / 2 : ℕ) : ZMod 2)

/-- The physical odd-section high-bit series `A(x)` of `Open(2m+1) mod 4` in `𝔽₂⟦x⟧`. -/
noncomputable def openOddHighSeries : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun m => ((openMod4Seq (2 * m + 1) / 2 : ℕ) : ZMod 2)

/-- The physical even-section high-bit series `B(x)` of `Open(2m) mod 4` in `𝔽₂⟦x⟧`. -/
noncomputable def openEvenHighSeries : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun m => ((openMod4Seq (2 * m) / 2 : ℕ) : ZMod 2)

/-- The physical low-bit series equals `openLowFormulaSeries` (and hence `uSeries`). -/
theorem openLowSeries_eq_formula : openLowSeries = openLowFormulaSeries := by
  ext n
  simp [openLowSeries, openLowFormulaSeries, openMod4Seq_eq_formula]

/-- The physical low-bit series satisfies `L² + L = x` in `𝔽₂⟦x⟧`. -/
theorem openLowSeries_sq_add_self : openLowSeries ^ 2 + openLowSeries = X := by
  rw [openLowSeries_eq_formula]
  exact openLowFormulaSeries_sq_add_self

/-- The physical high-bit series `H(x)` equals `openHighFormulaSeries`. -/
theorem openHighSeries_eq_formula : openHighSeries = openHighFormulaSeries := by
  ext n
  simp [openHighSeries, openHighFormulaSeries, openMod4Seq_eq_formula]

/-- The physical odd-section high-bit series `A(x)` equals `openOddHighFormulaSeries`. -/
theorem openOddHighSeries_eq_formula : openOddHighSeries = openOddHighFormulaSeries := by
  ext m
  simp [openOddHighSeries, openOddHighFormulaSeries, openMod4Seq_eq_formula]

/-- The physical even-section high-bit series `B(x)` equals `openEvenHighFormulaSeries`. -/
theorem openEvenHighSeries_eq_formula : openEvenHighSeries = openEvenHighFormulaSeries := by
  ext m
  simp [openEvenHighSeries, openEvenHighFormulaSeries, openMod4Seq_eq_formula]

/-- Interlacing identity `H = B² + x A²` for the physical open-meander high-bit series. -/
theorem openHighSeries_eq_interlace :
    openHighSeries = openEvenHighSeries ^ 2 + X * openOddHighSeries ^ 2 := by
  rw [openHighSeries_eq_formula, openEvenHighSeries_eq_formula, openOddHighSeries_eq_formula]
  exact openHighFormulaSeries_eq

/-- The physical open-meander high-bit series `H(x)` is annihilated by the irreducible
degree-8 minimal polynomial `openHighOcticPoly ∈ 𝔽₂[x][Y]`. -/
theorem openHighOcticPoly_eval_openHighSeries :
    Polynomial.eval₂ (Polynomial.coeToPowerSeries.ringHom (R := ZMod 2))
      openHighSeries openHighOcticPoly = 0 := by
  rw [openHighSeries_eq_formula]
  exact openHighOcticPoly_eval_openHighFormulaSeries

/-- The physical odd-section high-bit series `A(x)` is annihilated by the irreducible
degree-4 minimal polynomial `openOddHighQuarticPoly ∈ 𝔽₂[x][Y]`. -/
theorem openOddHighQuarticPoly_eval_openOddHighSeries :
    Polynomial.eval₂ (Polynomial.coeToPowerSeries.ringHom (R := ZMod 2))
      openOddHighSeries openOddHighQuarticPoly = 0 := by
  rw [openOddHighSeries_eq_formula]
  exact openOddHighQuarticPoly_eval_openOddHighFormulaSeries

/-- The physical even-section high-bit series `B(x)` is annihilated by the primitive
degree-8 polynomial `openEvenHighOcticPoly ∈ 𝔽₂[x][Y]`. -/
theorem openEvenHighOcticPoly_eval_openEvenHighSeries :
    Polynomial.eval₂ (Polynomial.coeToPowerSeries.ringHom (R := ZMod 2))
      openEvenHighSeries openEvenHighOcticPoly = 0 := by
  rw [openEvenHighSeries_eq_formula]
  exact openEvenHighOcticPoly_eval_openEvenHighFormulaSeries

/-- The `2`-kernel of the full 4-valued sequence `Open(N) mod 4` has exact cardinality `18`. -/
theorem openMod4_twoKernel_card : (twoKernel openMod4Seq).ncard = 18 := by
  rw [openMod4Seq_eq_formula]
  exact openMod4Formula_twoKernel_ncard

/-- The `2`-kernel of the full high bit `(Open(N) mod 4) / 2` has exact cardinality `15`. -/
theorem openHighBit_twoKernel_card :
    (twoKernel (fun n => openMod4Seq n / 2)).ncard = 15 := by
  rw [openMod4Seq_eq_formula]
  exact openHighBitFormula_twoKernel_ncard

/-- The `2`-kernel of the full low bit `Open(N) mod 2` has exact cardinality `3`. -/
theorem openLowBit_twoKernel_card :
    (twoKernel (fun n => openMod4Seq n % 2)).ncard = 3 := by
  rw [openMod4Seq_eq_formula]
  exact openLowBitFormula_twoKernel_ncard

/-- The `2`-kernel of the odd-section high bit has exact cardinality `7`. -/
theorem openOddHigh_twoKernel_card :
    (twoKernel (fun m => openMod4Seq (2 * m + 1) / 2)).ncard = 7 := by
  rw [openMod4Seq_eq_formula]
  exact openOddHighFormula_twoKernel_ncard

/-- The `2`-kernel of the even-section high bit has exact cardinality `12`. -/
theorem openEvenHigh_twoKernel_card :
    (twoKernel (fun m => openMod4Seq (2 * m) / 2)).ncard = 12 := by
  rw [openMod4Seq_eq_formula]
  exact openEvenHighFormula_twoKernel_ncard

/-- Number of crossing orders `1 ≤ N ≤ X` with `4 ∤ Open(N)`. -/
def openMod4SupportCount (X : ℕ) : ℕ :=
  ((Finset.Icc 1 X).filter fun n => openMeanderCount n % 4 ≠ 0).card

private theorem openMod4SupportCount_eq_formula (X : ℕ) :
    openMod4SupportCount X = openMod4FormulaSupportCount X := by
  unfold openMod4SupportCount openMod4FormulaSupportCount
  congr 1
  ext n
  simp only [Finset.mem_filter, and_congr_right_iff]
  intro _
  have h := congrFun openMod4Seq_eq_formula n
  dsimp [openMod4Seq] at h
  rw [h, Nat.mod_eq_of_lt (openMod4Formula_lt_four n)]

/-- Explicit cubic upper bound: `#{1 ≤ N ≤ X : 4 ∤ Open(N)} ≤ 64 (⌊log₂ X⌋ + 2)³`. -/
theorem openMod4_support_card_le (X : ℕ) :
    openMod4SupportCount X ≤ 64 * (Nat.log 2 X + 2) ^ 3 := by
  rw [openMod4SupportCount_eq_formula]
  exact openMod4FormulaSupportCount_le X

/-- Explicit cubic lower bound: `(⌊log₂ X⌋ / 4 - 2)³ ≤ #{1 ≤ N ≤ X : 4 ∤ Open(N)}`. -/
theorem openMod4_support_card_ge (X : ℕ) :
    (Nat.log 2 X / 4 - 2) ^ 3 ≤ openMod4SupportCount X := by
  rw [openMod4SupportCount_eq_formula]
  exact openMod4FormulaSupportCount_ge X

/-- Zero asymptotic density: almost every open meander count is divisible by `4`. -/
theorem openMod4_density_zero :
    Filter.Tendsto (fun X : ℕ => (openMod4SupportCount X : ℝ) / (X : ℝ))
      Filter.atTop (nhds 0) := by
  simpa only [openMod4SupportCount_eq_formula] using openMod4Formula_density_zero

end ModuloFourMeanders
