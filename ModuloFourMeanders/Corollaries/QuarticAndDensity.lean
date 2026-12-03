import Mathlib.RingTheory.PowerSeries.Basic
import ModuloFourMeanders.Core.Defs
import ModuloFourMeanders.Mod4.ClosedForms
import ModuloFourMeanders.Corollaries.FormulaAlgebra

/-!
# Physical Generating Series, Minimal Quartic, 2-Automaticity, and Density Zero

Connects the algebraic, irreducibility, 2-kernel, and density theorems of
`Corollaries.FormulaAlgebra` directly to the combinatorial meander counts
`closedMeanderCount` and `semiMeanderCount` via `Mod4.ClosedForms`.
-/

namespace ModuloFourMeanders

open PowerSeries

/-- The modulo-4 sequence of closed meander counts (`0` at index `0`). -/
def closedMod4Seq (n : ℕ) : ℕ := closedMeanderCount n % 4

/-- The modulo-4 sequence of semi-meander counts (`0` at index `0`). -/
def semiMod4Seq (n : ℕ) : ℕ := semiMeanderCount n % 4

/-- `closedMod4Formula n < 4` for all `n`. -/
theorem closedMod4Formula_lt_four (n : ℕ) : closedMod4Formula n < 4 := by
  unfold closedMod4Formula
  split_ifs <;> try omega
  · cases isPowTwo n <;> simp
  · cases mersenneOddPart (n / 8) <;> simp
  · cases isPowTwo (n / 8 + 1) <;> simp

/-- `semiMod4Formula n < 4` for all `n`. -/
theorem semiMod4Formula_lt_four (n : ℕ) : semiMod4Formula n < 4 := by
  unfold semiMod4Formula
  split_ifs
  · omega
  · omega
  · omega
  · split
    · cases isPowTwo n <;> simp
    · simp
    · cases isPowTwo (n - 2) <;> simp
    · cases isPowTwo (n + 1) <;> simp
    · cases mersenneOddPart (n / 8) <;> simp

/-- Pointwise equality `closedMod4Seq = closedMod4Formula`. -/
theorem closedMod4Seq_eq_formula : closedMod4Seq = closedMod4Formula := by
  funext n
  have h := closedMeanderCount_mod_four n
  rw [Nat.ModEq] at h
  simp only [closedMod4Seq, h, Nat.mod_eq_of_lt (closedMod4Formula_lt_four n)]

/-- Pointwise equality `semiMod4Seq = semiMod4Formula`. -/
theorem semiMod4Seq_eq_formula : semiMod4Seq = semiMod4Formula := by
  funext n
  have h := semiMeanderCount_mod_four n
  rw [Nat.ModEq] at h
  simp only [semiMod4Seq, h, Nat.mod_eq_of_lt (semiMod4Formula_lt_four n)]

/-- The physical odd closed-meander half-residue series `K(z) ∈ 𝔽₂⟦z⟧`. -/
noncomputable def closedOddSeries : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun m => if m = 0 then 0 else ((closedMeanderCount (2 * m + 1) / 2 : ℕ) : ZMod 2)

/-- The physical odd semi-meander half-residue series `B(z) ∈ 𝔽₂⟦z⟧`. -/
noncomputable def semiOddSeries : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun m => if m = 0 then 0 else ((semiMeanderCount (2 * m + 1) / 2 : ℕ) : ZMod 2)

/-- Helper: if `a ≡ b [MOD 4]`, then `((a / 2 : ℕ) : ZMod 2) = ((b / 2 : ℕ) : ZMod 2)`. -/
private theorem div_two_zmod_two_eq_of_modEq_four {a b : ℕ} (h : a ≡ b [MOD 4]) :
    ((a / 2 : ℕ) : ZMod 2) = ((b / 2 : ℕ) : ZMod 2) := by
  rw [Nat.ModEq] at h
  rw [ZMod.natCast_eq_natCast_iff]
  rw [Nat.ModEq]
  omega

/-- The physical odd closed-meander series equals the closed-form series `K`. -/
theorem closedOddSeries_eq_formula : closedOddSeries = closedOddFormulaSeries := by
  ext m
  simp only [closedOddSeries, closedOddFormulaSeries, coeff_mk]
  by_cases hm : m = 0
  · simp [hm]
  · simp only [hm, ↓reduceIte]
    exact div_two_zmod_two_eq_of_modEq_four (closedMeanderCount_mod_four (2 * m + 1))

/-- The physical odd semi-meander series equals the closed-form series `B`. -/
theorem semiOddSeries_eq_formula : semiOddSeries = semiOddFormulaSeries := by
  ext m
  simp only [semiOddSeries, semiOddFormulaSeries, coeff_mk]
  by_cases hm : m = 0
  · simp [hm]
  · simp only [hm, ↓reduceIte]
    exact div_two_zmod_two_eq_of_modEq_four (semiMeanderCount_mod_four (2 * m + 1))

/-- Affine shift identity `B = z K + z + z²` in `𝔽₂⟦z⟧`. -/
theorem semiOddSeries_eq_shift :
    semiOddSeries = X * closedOddSeries + (X + X ^ 2) := by
  rw [semiOddSeries_eq_formula, closedOddSeries_eq_formula]
  exact semiOddFormulaSeries_eq_shift

/-- Quadratic identity `K² + (1 + z) K = T + z + z²` in `𝔽₂⟦z⟧`. -/
theorem closedOddSeries_quad :
    closedOddSeries ^ 2 + (1 + X) * closedOddSeries = tSeries + X + X ^ 2 := by
  rw [closedOddSeries_eq_formula]
  exact closedOddFormulaSeries_quad

/-- **Theorem D(1):** The physical odd semi-meander series `B(z)` satisfies the
minimal monic quartic `B⁴ + (z + z² + z⁴) B² + (z² + z³) B + z⁵ + z⁶ + z⁸ = 0`. -/
theorem semiOddSeries_quartic_eq_zero :
    semiOddSeries ^ 4 + (X + X ^ 2 + X ^ 4) * semiOddSeries ^ 2 +
      (X ^ 2 + X ^ 3) * semiOddSeries + (X ^ 5 + X ^ 6 + X ^ 8) = 0 := by
  rw [semiOddSeries_eq_formula]
  exact semiOddFormulaSeries_quartic_eq_zero

/-- The physical odd closed-meander series `K(z)` satisfies the primitive quartic
`z K⁴ + (1 + z + z³) K² + (1 + z) K + z² + z³ + z⁵ = 0`. -/
theorem closedOddSeries_quartic_eq_zero :
    X * closedOddSeries ^ 4 + (1 + X + X ^ 3) * closedOddSeries ^ 2 +
      (1 + X) * closedOddSeries + (X ^ 2 + X ^ 3 + X ^ 5) = 0 := by
  rw [closedOddSeries_eq_formula]
  exact closedOddFormulaSeries_quartic_eq_zero

/-- Evaluating `semiQuarticPoly ∈ 𝔽₂[z][Y]` directly at `semiOddSeries ∈ 𝔽₂⟦z⟧` gives `0`. -/
theorem semiQuarticPoly_eval_semiOddSeries :
    Polynomial.eval₂ (Polynomial.coeToPowerSeries.ringHom (R := ZMod 2))
      semiOddSeries semiQuarticPoly = 0 := by
  simp only [semiQuarticPoly, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
    Polynomial.eval₂_X, Polynomial.eval₂_C,
    map_add, map_pow, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
  exact semiOddSeries_quartic_eq_zero

/-- Evaluating `closedQuarticPoly ∈ 𝔽₂[z][Y]` directly at `closedOddSeries ∈ 𝔽₂⟦z⟧` gives `0`. -/
theorem closedQuarticPoly_eval_closedOddSeries :
    Polynomial.eval₂ (Polynomial.coeToPowerSeries.ringHom (R := ZMod 2))
      closedOddSeries closedQuarticPoly = 0 := by
  simp only [closedQuarticPoly, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
    Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_one,
    map_add, map_one, map_pow, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
  exact closedOddSeries_quartic_eq_zero

/-- **Theorem D(1):** `semiOddSeries` is the unique root of the monic quartic
in `𝔽₂⟦z⟧` with linear coefficient `[z] B = 1`. -/
theorem semiOddSeries_unique_root (f : PowerSeries (ZMod 2)) :
    (f ^ 4 + (X + X ^ 2 + X ^ 4) * f ^ 2 + (X ^ 2 + X ^ 3) * f +
      (X ^ 5 + X ^ 6 + X ^ 8) = 0 ∧ PowerSeries.coeff 1 f = 1) ↔ f = semiOddSeries := by
  rw [semiOddSeries_eq_formula]
  exact semiOddFormulaSeries_unique_root f

/-- **Theorem D(1):** The `2`-kernel of `Closed(n) mod 4` has exact cardinality `9`. -/
theorem closedMod4_twoKernel_card : (twoKernel closedMod4Seq).ncard = 9 := by
  rw [closedMod4Seq_eq_formula]
  exact closedMod4Formula_twoKernel_ncard

/-- **Theorem D(1):** The `2`-kernel of `Semi(N) mod 4` has exact cardinality `14`. -/
theorem semiMod4_twoKernel_card : (twoKernel semiMod4Seq).ncard = 14 := by
  rw [semiMod4Seq_eq_formula]
  exact semiMod4Formula_twoKernel_ncard

/-- Number of orders `1 ≤ n ≤ X` with `4 ∤ Closed(n)`. -/
def closedMod4SupportCount (X : ℕ) : ℕ :=
  ((Finset.Icc 1 X).filter fun n => closedMeanderCount n % 4 ≠ 0).card

/-- Number of orders `1 ≤ N ≤ X` with `4 ∤ Semi(N)`. -/
def semiMod4SupportCount (X : ℕ) : ℕ :=
  ((Finset.Icc 1 X).filter fun n => semiMeanderCount n % 4 ≠ 0).card

private theorem closedMod4SupportCount_eq_formula (X : ℕ) :
    closedMod4SupportCount X = closedMod4FormulaSupportCount X := by
  unfold closedMod4SupportCount closedMod4FormulaSupportCount
  congr 1
  ext n
  simp only [Finset.mem_filter, and_congr_right_iff]
  intro _
  have h := congrFun closedMod4Seq_eq_formula n
  dsimp [closedMod4Seq] at h
  rw [h, Nat.mod_eq_of_lt (closedMod4Formula_lt_four n)]

private theorem semiMod4SupportCount_eq_formula (X : ℕ) :
    semiMod4SupportCount X = semiMod4FormulaSupportCount X := by
  unfold semiMod4SupportCount semiMod4FormulaSupportCount
  congr 1
  ext n
  simp only [Finset.mem_filter, and_congr_right_iff]
  intro _
  have h := congrFun semiMod4Seq_eq_formula n
  dsimp [semiMod4Seq] at h
  rw [h, Nat.mod_eq_of_lt (semiMod4Formula_lt_four n)]

/-- **Theorem D(3) (Explicit Upper Bound, Closed):**
`#{1 ≤ n ≤ X : 4 ∤ Closed(n)} ≤ 16 (⌊log₂ X⌋ + 2)²`. -/
theorem closedMod4_support_card_le (X : ℕ) :
    closedMod4SupportCount X ≤ 16 * (Nat.log 2 X + 2) ^ 2 := by
  rw [closedMod4SupportCount_eq_formula]
  exact closedMod4FormulaSupportCount_le X

/-- **Theorem D(3) (Explicit Upper Bound, Semi):**
`#{1 ≤ N ≤ X : 4 ∤ Semi(N)} ≤ 16 (⌊log₂ X⌋ + 2)²`. -/
theorem semiMod4_support_card_le (X : ℕ) :
    semiMod4SupportCount X ≤ 16 * (Nat.log 2 X + 2) ^ 2 := by
  rw [semiMod4SupportCount_eq_formula]
  exact semiMod4FormulaSupportCount_le X

/-- **Theorem D(3) (Zero Asymptotic Density, Closed):**
Almost every closed meander count is divisible by 4. -/
theorem closedMod4_density_zero :
    Filter.Tendsto (fun X : ℕ => (closedMod4SupportCount X : ℝ) / (X : ℝ))
      Filter.atTop (nhds 0) := by
  simpa only [closedMod4SupportCount_eq_formula] using closedMod4Formula_density_zero

/-- **Theorem D(3) (Zero Asymptotic Density, Semi):**
Almost every semi-meander count is divisible by 4. -/
theorem semiMod4_density_zero :
    Filter.Tendsto (fun X : ℕ => (semiMod4SupportCount X : ℝ) / (X : ℝ))
      Filter.atTop (nhds 0) := by
  simpa only [semiMod4SupportCount_eq_formula] using semiMod4Formula_density_zero

end ModuloFourMeanders
