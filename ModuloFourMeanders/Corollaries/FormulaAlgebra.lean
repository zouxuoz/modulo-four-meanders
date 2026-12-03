import ModuloFourMeanders.Core.Defs
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.ComputeDegree
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Algebra and support of the modulo-four residue formulas -/

namespace ModuloFourMeanders

open PowerSeries

private abbrev F := ZMod 2
private abbrev S := PowerSeries (ZMod 2)

private theorem powTwo_double (n : ℕ) : isPowTwo (2 * n) = isPowTwo n := by
  apply Bool.eq_iff_iff.mpr
  simp only [isPowTwo_iff]
  constructor
  · rintro ⟨a, h⟩
    cases a with
    | zero => simp at h
    | succ a => exact ⟨a, by rw [pow_succ] at h; omega⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a + 1, by rw [pow_succ']⟩

private theorem powTwo_odd (n : ℕ) : isPowTwo (2 * n + 1) = decide (n = 0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [isPowTwo_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨a, h⟩
    cases a with
    | zero => simp at h; omega
    | succ a => rw [pow_succ] at h; omega
  · rintro rfl
    exact ⟨0, rfl⟩

private theorem mersenne_odd (n : ℕ) : mersenneOddPart (2 * n + 1) = isPowTwo (n + 1) := by
  convert mersenneOddPart_two_mul_sub_one (j := n + 1) (by omega) using 2
  omega

/-- The series supported on powers of two. -/
noncomputable def uSeries : PowerSeries (ZMod 2) :=
  mk fun n => if isPowTwo n then 1 else 0

/-- The series supported on positive Mersenne numbers. -/
noncomputable def tSeries : PowerSeries (ZMod 2) :=
  mk fun n => if 1 ≤ n ∧ isPowTwo (n + 1) then 1 else 0

/-- The series supported on numbers with positive Mersenne odd part. -/
noncomputable def dSeries : PowerSeries (ZMod 2) :=
  mk fun n => if mersenneOddPart n then 1 else 0

/-- Odd closed residue bits, with the exceptional order one omitted. -/
noncomputable def closedOddFormulaSeries : PowerSeries (ZMod 2) :=
  mk fun m => if m = 0 then 0 else ((closedMod4Formula (2 * m + 1) / 2 : ℕ) : ZMod 2)

/-- Odd semi-meander residue bits, with the exceptional order one omitted. -/
noncomputable def semiOddFormulaSeries : PowerSeries (ZMod 2) :=
  mk fun m => if m = 0 then 0 else ((semiMod4Formula (2 * m + 1) / 2 : ℕ) : ZMod 2)

private theorem coeff_sq (f : S) (n : ℕ) :
    coeff n (f ^ 2) = if 2 ∣ n then coeff (n / 2) f else 0 := by
  have h := FiniteField.PowerSeries.expand_card f
  simp only [ZMod.card] at h
  rw [← h, coeff_expand]

private theorem coeff_shift (f : S) (n : ℕ) :
    coeff n (X * f) = if n = 0 then 0 else coeff (n - 1) f := by
  cases n <;> simp [mul_comm X, coeff_succ_mul_X]

theorem uSeries_sq_add_self : uSeries ^ 2 + uSeries = X := by
  ext n
  obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1 :=
    ⟨n / 2, by omega⟩
  · simp [coeff_sq, uSeries, powTwo_double, coeff_X, show 2 * k ≠ 1 by omega,
      CharTwo.add_self_eq_zero]
  · simp [coeff_sq, show ¬ 2 ∣ 2 * k + 1 by omega, coeff_X, uSeries, powTwo_odd]

private theorem coeff_t_even (k : ℕ) : coeff (2 * k) tSeries = 0 := by
  simp [tSeries, powTwo_odd]; omega

private theorem coeff_t_odd (k : ℕ) :
    coeff (2 * k + 1) tSeries = if isPowTwo (k + 1) then 1 else 0 := by
  simp [tSeries, show 2 * k + 1 + 1 = 2 * (k + 1) by omega, powTwo_double]

theorem tSeries_eq : X * tSeries ^ 2 + tSeries + X = 0 := by
  ext n
  obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1 :=
    ⟨n / 2, by omega⟩
  · cases k with
    | zero => simp [tSeries]
    | succ k =>
      simp [coeff_shift, coeff_sq, show ¬ 2 ∣ 2 * (k + 1) - 1 by omega,
        coeff_t_even, coeff_X, show 2 * (k + 1) ≠ 1 by omega]
  · cases k with
    | zero => simp [tSeries, coeff_sq, isPowTwo, CharTwo.add_self_eq_zero]
    | succ k =>
      rw [map_add, map_add, coeff_t_odd]
      simp [coeff_sq, tSeries, coeff_X, CharTwo.add_self_eq_zero]

theorem dSeries_sq_add_self : dSeries ^ 2 + dSeries = tSeries := by
  ext n
  obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1 :=
    ⟨n / 2, by omega⟩
  · simp [coeff_sq, coeff_t_even, dSeries, CharTwo.add_self_eq_zero]
  · simp [coeff_sq, show ¬ 2 ∣ 2 * k + 1 by omega, coeff_t_odd, dSeries, mersenne_odd]

private theorem closed_bit (m : ℕ) :
    coeff m closedOddFormulaSeries =
      if m % 4 < 2 then (if mersenneOddPart (m / 4) then 1 else 0)
      else if m % 4 = 2 ∧ isPowTwo (m / 4 + 1) then 1 else 0 := by
  cases m with
  | zero => simp [closedOddFormulaSeries]
  | succ n =>
    simp only [closedOddFormulaSeries, coeff_mk, Nat.succ_ne_zero, ite_false, closedMod4Formula]
    rw [ite_eq_right (by intro h; omega),
      ite_eq_right (by intro h; omega)]
    rw [show (2 * (n + 1) + 1) / 2 = n + 1 by omega,
      show (2 * (n + 1) + 1) / 8 = (n + 1) / 4 by omega]
    split_ifs <;> simp_all [Bool.toNat]

theorem closedOddFormulaSeries_eq :
    closedOddFormulaSeries = dSeries ^ 2 + X * dSeries ^ 4 := by
  ext n
  obtain ⟨k, h⟩ : ∃ k, n = 4 * k + n % 4 := ⟨n / 4, by omega⟩
  rw [show dSeries ^ 4 = (dSeries ^ 2) ^ 2 by ring]
  simp only [map_add, coeff_shift, coeff_sq, closed_bit, dSeries, coeff_mk]
  have hd := mersenneOddPart_two_mul k
  have ho := mersenne_odd k
  by_cases hk : k = 0
  · subst k
    have hn : n < 4 := by omega
    interval_cases n <;> norm_num [show mersenneOddPart 1 = true by
      exact (mersenne_odd 0).trans rfl, isPowTwo]
    decide
  · split_ifs <;> first | rfl | omega | grind

/-- The monic quartic for the semi-meander bits, with the outer variable the series value. -/
noncomputable def semiQuarticPoly : Polynomial (Polynomial (ZMod 2)) :=
  let z : Polynomial (ZMod 2) := Polynomial.X
  Polynomial.X ^ 4 + Polynomial.C (z + z ^ 2 + z ^ 4) * Polynomial.X ^ 2 +
    Polynomial.C (z ^ 2 + z ^ 3) * Polynomial.X + Polynomial.C (z ^ 5 + z ^ 6 + z ^ 8)

/-- The primitive quartic for the closed-meander bits. -/
noncomputable def closedQuarticPoly : Polynomial (Polynomial (ZMod 2)) :=
  let z : Polynomial (ZMod 2) := Polynomial.X
  Polynomial.C z * Polynomial.X ^ 4 + Polynomial.C (1 + z + z ^ 3) * Polynomial.X ^ 2 +
    Polynomial.C (1 + z) * Polynomial.X + Polynomial.C (z ^ 2 + z ^ 3 + z ^ 5)

private theorem series_two : (2 : S) = 0 := by
  simpa only [map_ofNat, map_zero] using
    congrArg (C (R := F)) (CharTwo.two_eq_zero : (2 : F) = 0)

theorem closedOddFormulaSeries_quad :
    closedOddFormulaSeries ^ 2 + (1 + X) * closedOddFormulaSeries = tSeries + X + X ^ 2 := by
  grind only [series_two, closedOddFormulaSeries_eq, dSeries_sq_add_self, tSeries_eq]

theorem closedOddFormulaSeries_quartic_eq_zero :
    X * closedOddFormulaSeries ^ 4 + (1 + X + X ^ 3) * closedOddFormulaSeries ^ 2 +
      (1 + X) * closedOddFormulaSeries + (X ^ 2 + X ^ 3 + X ^ 5) = 0 := by
  grind only [series_two, closedOddFormulaSeries_quad, tSeries_eq]

theorem closedOddFormulaSeries_unique (f : PowerSeries (ZMod 2)) (hf : constantCoeff f = 0)
    (he : f ^ 2 + (1 + X) * f = tSeries + X + X ^ 2) : f = closedOddFormulaSeries := by
  have h : (f - closedOddFormulaSeries) * (f - closedOddFormulaSeries - (1 + X)) = 0 := by
    grind only [series_two, closedOddFormulaSeries_quad]
  rcases mul_eq_zero.mp h with h | h
  · exact sub_eq_zero.mp h
  · have hh := congrArg constantCoeff h
    simp [hf, closedOddFormulaSeries, constantCoeff_mk] at hh

theorem semiOddFormulaSeries_eq_shift :
    semiOddFormulaSeries = X * closedOddFormulaSeries + (X + X ^ 2) := by
  ext m
  simp only [map_add, coeff_shift, coeff_X, coeff_X_pow, semiOddFormulaSeries, coeff_mk]
  by_cases hm : m < 3
  · interval_cases m <;> simp only [closedOddFormulaSeries, coeff_mk] <;> decide
  · simp only [closed_bit, semiMod4Formula]
    have ha : ¬ 2 * m + 1 < 7 := by omega
    have hb : m ≠ 0 := by omega
    have hc : m ≠ 1 := by omega
    have hd : m ≠ 2 := by omega
    simp only [ha, hb, hc, hd, ite_false, add_zero]
    let k := (m - 1) / 4
    have hk : k = (m - 1) / 4 := rfl
    have mh : m = 4 * k + (m - 1) % 4 + 1 := by omega
    have hr : (m - 1) % 4 < 4 := Nat.mod_lt _ (by decide)
    generalize he : (m - 1) % 4 = r at mh hr ⊢
    interval_cases r
    all_goals first
      | rw [show (2 * m + 1) % 8 = 3 by omega]
      | rw [show (2 * m + 1) % 8 = 5 by omega]
      | rw [show (2 * m + 1) % 8 = 7 by omega]
      | rw [show (2 * m + 1) % 8 = 1 by omega]
    all_goals dsimp
    all_goals first
      | rw [show 2 * m + 1 + 1 = 2 * (2 * (2 * (k + 1))) by omega, powTwo_double,
          powTwo_double, powTwo_double, hk]
      | rw [show (2 * m + 1) / 8 = (m - 1) / 4 by omega]
      | norm_num
    all_goals clear mh he hr hk
    all_goals split_ifs <;> simp_all [Bool.toNat]

theorem semiOddFormulaSeries_quartic_eq_zero :
    semiOddFormulaSeries ^ 4 + (X + X ^ 2 + X ^ 4) * semiOddFormulaSeries ^ 2 +
      (X ^ 2 + X ^ 3) * semiOddFormulaSeries + (X ^ 5 + X ^ 6 + X ^ 8) = 0 := by
  grind only [series_two, semiOddFormulaSeries_eq_shift, closedOddFormulaSeries_quartic_eq_zero]

private abbrev semiEquation (f : S) :=
  f ^ 4 + (X + X ^ 2 + X ^ 4) * f ^ 2 + (X ^ 2 + X ^ 3) * f +
    (X ^ 5 + X ^ 6 + X ^ 8) = 0

theorem semiOddFormulaSeries_root_iff (f : PowerSeries (ZMod 2)) :
    f ^ 4 + (X + X ^ 2 + X ^ 4) * f ^ 2 + (X ^ 2 + X ^ 3) * f +
      (X ^ 5 + X ^ 6 + X ^ 8) = 0 ↔
      f = semiOddFormulaSeries ∨ f = semiOddFormulaSeries + (X + X ^ 2) := by
  change semiEquation f ↔ _
  let g := f - semiOddFormulaSeries
  let q := g ^ 2 + (X + X ^ 2) * g
  constructor
  · intro h
    have hq : q * (q + X) = 0 := by
      unfold q g
      unfold semiEquation at h
      grind only [series_two, semiOddFormulaSeries_quartic_eq_zero]
    rcases mul_eq_zero.mp hq with hq | hq
    · have hg : g * (g + (X + X ^ 2)) = 0 := by grind only
      rcases mul_eq_zero.mp hg with h | h <;> grind only [series_two]
    · have hc := congrArg constantCoeff hq
      have hc₀ : constantCoeff g = 0 := by simpa [q] using hc
      have hl := congrArg (coeff 1) hq
      rw [show q = g ^ 2 + X * (g + X * g) by dsimp [q]; ring] at hl
      simp [coeff_sq, coeff_zero_eq_constantCoeff, hc₀] at hl
  · rintro (rfl | rfl) <;> unfold semiEquation <;>
      grind only [series_two, semiOddFormulaSeries_quartic_eq_zero]

theorem semiOddFormulaSeries_unique_root (f : PowerSeries (ZMod 2)) :
    (f ^ 4 + (X + X ^ 2 + X ^ 4) * f ^ 2 + (X ^ 2 + X ^ 3) * f +
      (X ^ 5 + X ^ 6 + X ^ 8) = 0 ∧ coeff 1 f = 1) ↔ f = semiOddFormulaSeries := by
  have hl : coeff 1 semiOddFormulaSeries = 1 := by
    rw [semiOddFormulaSeries, coeff_mk]
    decide
  rw [semiOddFormulaSeries_root_iff]
  constructor
  · rintro ⟨rfl | rfl, h⟩
    · rfl
    · simp [coeff_X_pow, hl, CharTwo.add_self_eq_zero] at h
  · rintro rfl
    exact ⟨Or.inl rfl, hl⟩

private theorem powTwo_block {n : ℕ} (hn : 8 ≤ n) :
    isPowTwo n = (decide (n % 8 = 0) && isPowTwo (n / 8)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, isPowTwo_iff]
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 3 := by
      refine ⟨a - 3, ?_⟩
      by_contra! h
      have hh : a < 3 := by omega
      interval_cases a <;> simp_all
    rw [pow_add] at ha
    exact ⟨by omega, b, by omega⟩
  · rintro ⟨hm, b, hb⟩
    exact ⟨b + 3, by rw [pow_add]; omega⟩

private abbrev pBit (n : ℕ) := 2 * (isPowTwo n).toNat
private abbrev dBit (n : ℕ) := 2 * (mersenneOddPart n).toNat

/-- The eight residue classes away from the initial block. -/
private theorem blockValues (k : ℕ) (hk : 0 < k) (r : Fin 8) :
    closedMod4Formula (8 * k + r) =
      ![pBit k, dBit k, 0, dBit k, 0, pBit (k + 1), 0, 0] r ∧
    semiMod4Formula (8 * k + r) =
      ![pBit k, 0, pBit k, dBit k, dBit k, dBit k, dBit k, pBit (k + 1)] r := by
  fin_cases r <;> dsimp [closedMod4Formula, semiMod4Formula, pBit, dBit]
  all_goals
    simp only [powTwo_block (n := 8 * k) (by omega),
      powTwo_block (n := 8 * k + 2) (by omega), powTwo_block (n := 8 * k + 4) (by omega),
      powTwo_block (n := 8 * k + 6) (by omega),
      show 8 * k + 7 + 1 = 8 * (k + 1) by omega,
      show 8 * k + 2 - 2 = 8 * k by omega,
      powTwo_block (n := 8 * (k + 1)) (by omega)]
    simp
    grind

/-- All binary sections of a sequence, including the section of length zero. -/
def twoKernel (f : ℕ → ℕ) : Set (ℕ → ℕ) :=
  {g | ∃ k r : ℕ, r < 2 ^ k ∧ g = fun n => f (2 ^ k * n + r)}

/-- Number of positive orders through the cutoff with nonzero closed residue. -/
def closedMod4FormulaSupportCount (X : ℕ) : ℕ :=
  ((Finset.Icc 1 X).filter fun n => closedMod4Formula n % 4 ≠ 0).card

/-- Number of positive orders through the cutoff with nonzero semi-meander residue. -/
def semiMod4FormulaSupportCount (X : ℕ) : ℕ :=
  ((Finset.Icc 1 X).filter fun n => semiMod4Formula n % 4 ≠ 0).card

private theorem mersenne_of_power {k : ℕ} (h : isPowTwo k = true) :
    mersenneOddPart k = true := by
  obtain ⟨a, rfl⟩ := (isPowTwo_iff _).mp h
  exact (mersenneOddPart_iff _).mpr ⟨a, 1, by decide, by simp⟩

private theorem support_block (n : ℕ)
    (hn : closedMod4Formula n % 4 ≠ 0 ∨ semiMod4Formula n % 4 ≠ 0) :
    mersenneOddPart (n / 8) = true ∨ mersenneOddPart (n / 8 + 1) = true := by
  let k := n / 8
  let r : Fin 8 := ⟨n % 8, Nat.mod_lt _ (by decide)⟩
  have he : n = 8 * k + r := by dsimp [k, r]; omega
  change mersenneOddPart k = true ∨ mersenneOddPart (k + 1) = true
  by_cases hk : k = 0
  · right
    rw [hk]
    exact (mersenne_odd 0).trans rfl
  · have h := blockValues k (by omega) r
    rw [he, h.1, h.2] at hn
    by_contra! hf
    have hp : isPowTwo k = false := by
      cases h : isPowTwo k
      · rfl
      · simp_all [mersenne_of_power h]
    have hq : isPowTwo (k + 1) = false := by
      cases h : isPowTwo (k + 1)
      · rfl
      · simp_all [mersenne_of_power h]
    clear_value r
    clear he h
    fin_cases r <;> simp_all [pBit, dBit]

private def supportCover (X : ℕ) : Finset ℕ :=
  let L := Nat.log 2 X + 2
  Finset.univ.image fun i : Fin L × Fin L × Fin 2 × Fin 8 =>
    8 * (2 ^ i.1.val * (2 ^ i.2.1.val - 1) - i.2.2.1.val) + i.2.2.2.val

private theorem mem_supportCover {X n : ℕ} (hn : n ∈ Finset.Icc 1 X)
    (hs : closedMod4Formula n % 4 ≠ 0 ∨ semiMod4Formula n % 4 ≠ 0) :
    n ∈ supportCover X := by
  obtain ⟨hn₁, hn₂⟩ := Finset.mem_Icc.mp hn
  obtain ⟨c, hc, hd⟩ : ∃ c : ℕ, c < 2 ∧ mersenneOddPart (n / 8 + c) = true := by
    rcases support_block n hs with h | h
    · exact ⟨0, by decide, h⟩
    · exact ⟨1, by decide, h⟩
  obtain ⟨a, r, hr, he⟩ := (mersenneOddPart_iff _).mp hd
  obtain ⟨b, rfl⟩ : ∃ b, r = b + 1 := ⟨r - 1, by omega⟩
  have hb := Nat.two_pow_pos b
  have ha := Nat.two_pow_pos a
  rw [pow_succ] at he
  have hfactor : 1 ≤ 2 ^ b * 2 - 1 := by omega
  have hA := Nat.le_mul_of_pos_right (2 ^ a) hfactor
  have hB := Nat.le_mul_of_pos_left (2 ^ b * 2 - 1) ha
  have la := Nat.le_log_of_pow_le (by decide : 1 < 2) (show 2 ^ a ≤ X by omega)
  have lb := Nat.le_log_of_pow_le (by decide : 1 < 2) (show 2 ^ b ≤ X by omega)
  apply Finset.mem_image.mpr
  refine ⟨(⟨a, by omega⟩, ⟨b + 1, by omega⟩, ⟨c, hc⟩, ⟨n % 8, Nat.mod_lt _ (by decide)⟩),
    Finset.mem_univ _, ?_⟩
  dsimp
  rw [pow_succ, ← he]
  omega

private theorem supportCover_card (X : ℕ) :
    (supportCover X).card ≤ 16 * (Nat.log 2 X + 2) ^ 2 := by
  refine Finset.card_image_le.trans ?_
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  exact le_of_eq (by ring)

theorem closedMod4FormulaSupportCount_le (X : ℕ) :
    closedMod4FormulaSupportCount X ≤ 16 * (Nat.log 2 X + 2) ^ 2 := by
  apply le_trans (Finset.card_le_card ?_) (supportCover_card X)
  intro n h
  obtain ⟨hn, hs⟩ := Finset.mem_filter.mp h
  exact mem_supportCover hn (Or.inl hs)

theorem semiMod4FormulaSupportCount_le (X : ℕ) :
    semiMod4FormulaSupportCount X ≤ 16 * (Nat.log 2 X + 2) ^ 2 := by
  apply le_trans (Finset.card_le_card ?_) (supportCover_card X)
  intro n h
  obtain ⟨hn, hs⟩ := Finset.mem_filter.mp h
  exact mem_supportCover hn (Or.inr hs)

open Filter Topology

private theorem density_of_bound (f : ℕ → ℕ)
    (hf : ∀ X, f X ≤ 16 * (Nat.log 2 X + 2) ^ 2) :
    Tendsto (fun X : ℕ => (f X : ℝ) / X) atTop (𝓝 0) := by
  have ht : Tendsto (fun X : ℕ => Nat.log 2 X + 2) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (2 ^ b)] with X hX
    have := Nat.le_log_of_pow_le (by decide : 1 < 2) hX
    omega
  have hlim := (tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1 : ℝ) < 2)).comp ht
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ (by
    simpa using hlim.const_mul 64)
  filter_upwards [eventually_ge_atTop 1] with X hX
  have hp : (2 : ℝ) ^ Nat.log 2 X ≤ X := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : X ≠ 0)
  have hb : (f X : ℝ) ≤ 16 * ((Nat.log 2 X : ℝ) + 2) ^ 2 := by exact_mod_cast hf X
  rw [pow_add]
  calc
    _ ≤ 16 * ((Nat.log 2 X : ℝ) + 2) ^ 2 / 2 ^ Nat.log 2 X :=
      div_le_div₀ (by positivity) hb (by positivity) hp
    _ = _ := by ring

theorem closedMod4Formula_density_zero :
    Tendsto (fun X : ℕ => (closedMod4FormulaSupportCount X : ℝ) / X) atTop (𝓝 0) :=
  density_of_bound _ closedMod4FormulaSupportCount_le

theorem semiMod4Formula_density_zero :
    Tendsto (fun X : ℕ => (semiMod4FormulaSupportCount X : ℝ) / X) atTop (𝓝 0) :=
  density_of_bound _ semiMod4FormulaSupportCount_le

private abbrev Seq := ℕ → ℕ

private def interlace (a b : Seq) (n : ℕ) : ℕ :=
  if n % 2 = 0 then a (n / 2) else b (n / 2)

private def initial (v : ℕ) (a : Seq) (n : ℕ) := if n = 0 then v else a n
private def silent : Seq := fun _ => 0
private def nextPower : Seq := fun n => pBit (n + 1)

private theorem interlace_even (a b : Seq) (n : ℕ) : interlace a b (2 * n) = a n := by
  simp [interlace]

private theorem interlace_odd (a b : Seq) (n : ℕ) : interlace a b (2 * n + 1) = b n := by
  simp [interlace, show (2 * n + 1) / 2 = n by omega]

private def closedStates : Fin 9 → Seq :=
  let zeroBit := initial 2 silent
  let marked := initial 1 dBit
  let right := interlace dBit silent
  let odd := interlace marked right
  ![interlace pBit odd, pBit, odd, zeroBit, marked, right, silent, nextPower, dBit]

private def semiStates : Fin 14 → Seq :=
  let marked := initial 2 dBit
  let spike := initial 1 silent
  let lower := interlace pBit dBit
  let upper := interlace (initial 1 pBit) dBit
  let edge := interlace spike marked
  let odd := interlace edge marked
  let even := interlace lower upper
  ![interlace even odd, even, odd, lower, upper, edge, marked, pBit, dBit,
    initial 1 pBit, spike, nextPower, initial 2 silent, silent]

private def closedStep (i : Fin 9) (b : Fin 2) : Fin 9 :=
  if b = 0 then ![1, 1, 4, 3, 4, 8, 6, 3, 8] i else ![2, 3, 5, 6, 7, 6, 6, 7, 7] i

private def semiStep (i : Fin 14) (b : Fin 2) : Fin 14 :=
  if b = 0 then ![1, 3, 5, 7, 9, 10, 6, 7, 8, 9, 10, 12, 12, 13] i
  else ![2, 4, 6, 8, 8, 6, 11, 12, 11, 12, 13, 11, 13, 13] i

private theorem terminal_even (n : ℕ) :
    pBit (2 * n) = pBit n ∧ dBit (2 * n) = dBit n ∧
      nextPower (2 * n) = initial 2 silent n := by
  simp [pBit, dBit, nextPower, powTwo_double, powTwo_odd, initial, silent, Bool.toNat]

private theorem terminal_odd (n : ℕ) :
    pBit (2 * n + 1) = initial 2 silent n ∧ dBit (2 * n + 1) = nextPower n ∧
      nextPower (2 * n + 1) = nextPower n := by
  simp [pBit, dBit, nextPower, powTwo_odd, mersenne_odd, initial, silent, Bool.toNat,
    show 2 * n + 1 + 1 = 2 * (n + 1) by omega, powTwo_double]

private theorem initial_odd (v : ℕ) (f : Seq) (n : ℕ) :
    initial v f (2 * n + 1) = f (2 * n + 1) := by simp [initial]

private theorem initial_p_even (v n : ℕ) : initial v pBit (2 * n) = initial v pBit n := by
  simp [initial, (terminal_even n).1]

private theorem initial_d_even (v n : ℕ) : initial v dBit (2 * n) = initial v dBit n := by
  simp [initial, (terminal_even n).2.1]

private theorem initial_zero_even (v n : ℕ) : initial v silent (2 * n) = initial v silent n := by
  simp [initial, silent]

private theorem closed_step (i : Fin 9) (b : Fin 2) (n : ℕ) :
    closedStates i (2 * n + b) = closedStates (closedStep i b) n := by
  fin_cases i <;> fin_cases b
  all_goals first
    | exact interlace_even _ _ n
    | exact interlace_odd _ _ n
    | exact (terminal_even n).1
    | exact (terminal_even n).2.1
    | exact (terminal_even n).2.2
    | exact (terminal_odd n).1
    | exact (terminal_odd n).2.1
    | exact (terminal_odd n).2.2
    | exact initial_d_even _ _
    | exact initial_zero_even _ _
    | exact initial_odd _ _ _
    | exact (initial_odd _ _ _).trans (terminal_odd n).2.1
    | rfl

private theorem semi_step (i : Fin 14) (b : Fin 2) (n : ℕ) :
    semiStates i (2 * n + b) = semiStates (semiStep i b) n := by
  fin_cases i <;> fin_cases b
  all_goals first
    | exact interlace_even _ _ n
    | exact interlace_odd _ _ n
    | exact (terminal_even n).1
    | exact (terminal_even n).2.1
    | exact (terminal_even n).2.2
    | exact (terminal_odd n).1
    | exact (terminal_odd n).2.1
    | exact (terminal_odd n).2.2
    | exact initial_p_even _ _
    | exact initial_d_even _ _
    | exact initial_zero_even _ _
    | exact initial_odd _ _ _
    | exact (initial_odd _ _ _).trans (terminal_odd n).2.1
    | exact (initial_odd _ _ _).trans (terminal_odd n).1
    | rfl

private def readBits {m : ℕ} (step : Fin m → Fin 2 → Fin m) (i : Fin m) : ℕ → ℕ → Fin m
  | 0, _ => i
  | k + 1, r => readBits step (step i ⟨r % 2, Nat.mod_lt _ (by decide)⟩) k (r / 2)

private theorem readBits_spec {m : ℕ} (state : Fin m → Seq) (step : Fin m → Fin 2 → Fin m)
    (hs : ∀ i b n, state i (2 * n + b.val) = state (step i b) n)
    (i : Fin m) (k r n : ℕ) (hr : r < 2 ^ k) :
    state i (2 ^ k * n + r) = state (readBits step i k r) n := by
  induction k generalizing i r with
  | zero => simp_all [readBits]
  | succ k ih =>
    rw [readBits, ← ih _ _ (by rw [pow_succ] at hr; omega), ← hs, pow_succ']
    congr 1
    dsimp
    rw [Nat.mul_assoc]
    omega

private theorem kernel_range {m : ℕ} (state : Fin m → Seq) (step : Fin m → Fin 2 → Fin m)
    (hs : ∀ i b n, state i (2 * n + b.val) = state (step i b) n) (start : Fin m)
    (reach : ∀ i, ∃ k : Fin 5, ∃ r : Fin (2 ^ k.val), readBits step start k r = i) :
    twoKernel (state start) = Set.range state := by
  ext g
  constructor
  · rintro ⟨k, r, hr, rfl⟩
    exact ⟨_, funext fun n => (readBits_spec state step hs start k r n hr).symm⟩
  · rintro ⟨i, rfl⟩
    obtain ⟨k, r, hr⟩ := reach i
    exact ⟨k, r, r.isLt, funext fun n => hr ▸ (readBits_spec state step hs start k r n r.isLt).symm⟩

private theorem distinct_states {m : ℕ} (state : Fin m → Seq) (step : Fin m → Fin 2 → Fin m)
    (hs : ∀ i b n, state i (2 * n + b.val) = state (step i b) n) (out : Fin m → ℕ)
    (ho : ∀ i, state i 0 = out i)
    (hd : ∀ i j, i ≠ j → ∃ r : Fin 16, out (readBits step i 4 r) ≠ out (readBits step j 4 r)) :
    Function.Injective state := by
  intro i j h
  by_contra hij
  obtain ⟨r, hr⟩ := hd i j hij
  apply hr
  simpa only [← ho, ← readBits_spec state step hs _ 4 r 0 r.isLt] using
    congrFun h (2 ^ 4 * 0 + r)

private theorem initial_states (n : ℕ) :
    closedStates 0 n = closedMod4Formula n ∧ semiStates 0 n = semiMod4Formula n := by
  let k := n / 8
  let r : Fin 8 := ⟨n % 8, Nat.mod_lt _ (by decide)⟩
  have hn : n = 2 ^ 3 * k + r := by dsimp [k, r]; omega
  rw [hn, readBits_spec _ _ closed_step 0 3 r k r.isLt,
    readBits_spec _ _ semi_step 0 3 r k r.isLt]
  clear_value k r
  clear hn n
  by_cases hk : k = 0
  · subst k
    fin_cases r <;> decide
  · obtain ⟨hc, hs⟩ := blockValues k (by omega) r
    rw [show (2 : ℕ) ^ 3 = 8 by decide, hc, hs]
    fin_cases r <;>
      simp [readBits, closedStep, semiStep, closedStates, semiStates, initial, hk, silent,
        nextPower]

private theorem closed_range : twoKernel closedMod4Formula = Set.range closedStates := by
  rw [← show closedStates 0 = closedMod4Formula from funext fun n => (initial_states n).1]
  exact kernel_range _ _ closed_step 0 (by decide)

private theorem semi_range : twoKernel semiMod4Formula = Set.range semiStates := by
  rw [← show semiStates 0 = semiMod4Formula from funext fun n => (initial_states n).2]
  exact kernel_range _ _ semi_step 0 (by decide)

theorem closedMod4Formula_twoKernel_finite : (twoKernel closedMod4Formula).Finite :=
  closed_range ▸ Set.finite_range _

theorem semiMod4Formula_twoKernel_finite : (twoKernel semiMod4Formula).Finite :=
  semi_range ▸ Set.finite_range _

theorem closedMod4Formula_twoKernel_ncard : (twoKernel closedMod4Formula).ncard = 9 := by
  rw [closed_range, Set.ncard_range_of_injective]
  · simp
  · apply distinct_states _ _ closed_step ![0, 0, 1, 2, 1, 0, 0, 2, 0]
    · intro i
      fin_cases i <;> decide
    · decide

theorem semiMod4Formula_twoKernel_ncard : (twoKernel semiMod4Formula).ncard = 14 := by
  rw [semi_range, Set.ncard_range_of_injective]
  · simp
  · apply distinct_states _ _ semi_step ![0, 0, 1, 0, 1, 1, 2, 0, 0, 1, 1, 2, 2, 0]
    · intro i
      fin_cases i <;> decide
    · decide

section Irreducibility

private abbrev Four := QuadraticAlgebra (ZMod 2) 1 1
private instance : Fact (∀ x : ZMod 2, x ^ 2 ≠ 1 + 1 * x) := ⟨by decide⟩
private instance : Fintype Four := Fintype.ofEquiv _ (QuadraticAlgebra.equivProd 1 1).symm

private def w : Four := ⟨0, 1⟩

private noncomputable def specialized : Polynomial Four :=
  Polynomial.X ^ 4 + Polynomial.C (1 + w) * Polynomial.X ^ 2 +
    Polynomial.C w * Polynomial.X + 1

private theorem specialized_irreducible : Irreducible specialized := by
  have hm : specialized.Monic := by unfold specialized; monicity!
  have hd : specialized.natDegree = 4 := by unfold specialized; compute_degree!
  rw [hm.irreducible_iff_natDegree']
  constructor
  · intro h
    simp_all
  · intro f g hf hg he hdeg
    rw [Finset.mem_Ioc, hd] at hdeg
    have ht := hf.natDegree_mul hg
    rw [he, hd] at ht
    obtain h | h : g.natDegree = 1 ∨ g.natDegree = 2 := by omega
    · have hval := congrArg (Polynomial.eval (-g.coeff 0)) he
      rw [Polynomial.eval_mul, hg.eq_X_add_C h] at hval
      have hv : ∀ x : Four, x ^ 4 + (1 + w) * x ^ 2 + w * x + 1 ≠ 0 := by decide
      apply hv (-g.coeff 0)
      simpa [specialized] using hval.symm
    · have h' : f.natDegree = 2 := by omega
      have f₂ : f.coeff 2 = 1 := by simpa only [h'] using hf.coeff_natDegree
      have g₂ : g.coeff 2 = 1 := by simpa only [h] using hg.coeff_natDegree
      have f₃ : f.coeff 3 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have g₃ : g.coeff 3 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have impossible : ∀ a b c d : Four, ¬(a * c = 1 ∧ a * d + b * c = w ∧
          a + b * d + c = 1 + w ∧ b + d = 0) := by decide
      apply impossible (f.coeff 0) (f.coeff 1) (g.coeff 0) (g.coeff 1)
      have hc (n : ℕ) := congrArg (fun p : Polynomial Four => p.coeff n) he
      have e₀ := hc 0
      have e₁ := hc 1
      have e₂ := hc 2
      have e₃ := hc 3
      simp only [specialized, Polynomial.coeff_add, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_one, Polynomial.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e₀ e₁ e₂ e₃
      norm_num [Finset.sum_range_succ, f₂, g₂, f₃, g₃] at e₀ e₁ e₂ e₃
      exact ⟨e₀, e₁, e₂, by simpa [Polynomial.coeff_one] using e₃⟩

private theorem monic_four {R : Type*} [CommRing R] (a b c : R) :
    (Polynomial.X ^ 4 + Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X +
      Polynomial.C c).Monic := by monicity!

private theorem degree_four {R : Type*} [CommRing R] [Nontrivial R] (a b c : R) :
    (Polynomial.X ^ 4 + Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X +
      Polynomial.C c).natDegree = 4 := by compute_degree!

theorem semiQuarticPoly_monic : semiQuarticPoly.Monic := monic_four _ _ _

theorem semiQuarticPoly_natDegree : semiQuarticPoly.natDegree = 4 := degree_four _ _ _

theorem semiQuarticPoly_irreducible : Irreducible semiQuarticPoly := by
  let φ := Polynomial.eval₂RingHom (algebraMap (ZMod 2) Four) w
  apply semiQuarticPoly_monic.irreducible_of_irreducible_map φ
  convert specialized_irreducible using 1
  have hw : φ Polynomial.X = w := Polynomial.eval₂_X ..
  simp only [semiQuarticPoly, specialized, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
  have ha : φ (Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 4) = 1 + w := by
    rw [map_add, map_add, map_pow, map_pow, hw]; decide
  have hb : φ (Polynomial.X ^ 2 + Polynomial.X ^ 3) = w := by
    rw [map_add, map_pow, map_pow, hw]; decide
  have hc : φ (Polynomial.X ^ 5 + Polynomial.X ^ 6 + Polynomial.X ^ 8) = 1 := by
    rw [map_add, map_add, map_pow, map_pow, map_pow, hw]; decide
  rw [ha, hb, hc, Polynomial.C_1]

theorem semiQuarticPoly_irreducible_ratFunc :
    Irreducible (semiQuarticPoly.map
      (algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)))) :=
  semiQuarticPoly_monic.irreducible_iff_irreducible_map_fraction_map.mp semiQuarticPoly_irreducible

theorem closedQuarticPoly_irreducible_ratFunc :
    Irreducible (closedQuarticPoly.map
      (algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)))) := by
  let φ := algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2))
  let z := φ Polynomial.X
  have hz : z ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr Polynomial.X_ne_zero
  let := invertibleOfNonzero hz
  let e := Polynomial.algEquivCMulXAddC z (z + z ^ 2)
  have hi := semiQuarticPoly_irreducible_ratFunc.map e.toRingEquiv.toMulEquiv
  change Irreducible (e (semiQuarticPoly.map φ)) at hi
  have hmul : e (semiQuarticPoly.map φ) =
      closedQuarticPoly.map φ * Polynomial.C z ^ 3 := by
    have htwo : (2 : Polynomial (RatFunc (ZMod 2))) = 0 := by
      simpa only [map_ofNat, map_zero] using
        congrArg (Polynomial.C.comp (φ.comp Polynomial.C)) (CharTwo.two_eq_zero : (2 : ZMod 2) = 0)
    simp only [semiQuarticPoly, closedQuarticPoly, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C, e, Polynomial.algEquivCMulXAddC_apply,
      Polynomial.map_one, Polynomial.algebraMap_eq, map_mul, Polynomial.aeval_X,
      Polynomial.aeval_C, map_one, map_add, map_pow, z]
    grind only
  rw [hmul] at hi
  exact (irreducible_mul_isUnit (((isUnit_iff_ne_zero.mpr hz).map Polynomial.C).pow 3)).mp hi

theorem closedQuarticPoly_irreducible : Irreducible closedQuarticPoly := by
  have hp : closedQuarticPoly.IsPrimitive := by
    intro a ha
    have hd := (Polynomial.C_dvd_iff_dvd_coeff _ _).mp ha
    have h₄ := hd 4
    have h₁ := hd 1
    simp only [closedQuarticPoly, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at h₁ h₄
    norm_num at h₁ h₄
    exact isUnit_of_dvd_one ((dvd_add_left h₄).mp h₁)
  exact hp.irreducible_iff_irreducible_map_fraction_map.mpr closedQuarticPoly_irreducible_ratFunc

end Irreducibility

end ModuloFourMeanders
