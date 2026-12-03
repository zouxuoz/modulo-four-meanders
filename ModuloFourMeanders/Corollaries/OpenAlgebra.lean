import ModuloFourMeanders.Core.Defs
import ModuloFourMeanders.Corollaries.FormulaAlgebra

/-! # Algebra and support of the open-meander residue formula

The binary sections and quadratic norms follow the generating-series identities in
R14-04, §7. The support bounds use the three independent exponents from §5.
-/

namespace ModuloFourMeanders

open PowerSeries

private abbrev F := ZMod 2
private abbrev S := PowerSeries F

private theorem power_even (n : ℕ) : isPowTwo (2 * n) = isPowTwo n := by
  apply Bool.eq_iff_iff.mpr
  simp only [isPowTwo_iff]
  constructor
  · rintro ⟨a, h⟩
    cases a with
    | zero => simp at h
    | succ a => exact ⟨a, by rw [pow_succ] at h; omega⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a + 1, by rw [pow_succ']⟩

private theorem power_odd (n : ℕ) : isPowTwo (2 * n + 1) = decide (n = 0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [isPowTwo_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨a, h⟩
    cases a with
    | zero => simp at h; omega
    | succ a => rw [pow_succ] at h; omega
  · rintro rfl
    exact ⟨0, rfl⟩

private theorem oddPart_odd_input (n : ℕ) (h : n % 2 = 1) : oddPart n = n := by
  conv_lhs => rw [oddPart]
  simp [h]

private theorem oddPart_pow_mul (a t : ℕ) : oddPart (2 ^ a * t) = oddPart t := by
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ', Nat.mul_assoc, oddPart_two_mul, ih]

private theorem oddPart_eq_one (n : ℕ) : decide (oddPart n = 1) = isPowTwo n := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, isPowTwo_iff]
  constructor
  · intro h
    obtain ⟨a, ha⟩ := eq_pow_two_mul_oddPart (n := n) (by rintro rfl; simp at h)
    exact ⟨a, by simpa [h] using ha⟩
  · rintro ⟨a, rfl⟩
    rw [show 2 ^ a = 2 ^ a * 1 by simp, oddPart_pow_mul]
    exact oddPart_two_mul_add_one 0

private def jBit (n : ℕ) : Bool :=
  decide (oddPart n % 4 = 1) && mersenneOddPart (oddPart n / 4)

private def tBit (n : ℕ) : Bool := decide (1 ≤ n) && isPowTwo (n + 1)

private def oddClosedBit (n : ℕ) : Bool :=
  if n % 4 < 2 then mersenneOddPart (n / 4)
  else decide (n % 4 = 2) && isPowTwo (n / 4 + 1)

private theorem mersenne_odd_input (n : ℕ) :
    mersenneOddPart (2 * n + 1) = isPowTwo (n + 1) := by
  convert mersenneOddPart_two_mul_sub_one (j := n + 1) (by omega) using 2
  omega

private theorem oddClosed_high (n : ℕ) :
    closedMod4Formula (2 * n + 1) / 2 = (oddClosedBit n).toNat := by
  cases n with
  | zero => decide
  | succ n =>
    unfold closedMod4Formula oddClosedBit
    rw [ite_eq_right (by omega), ite_eq_right (by omega),
      show (2 * (n + 1) + 1) / 2 = n + 1 by omega,
      show (2 * (n + 1) + 1) / 8 = (n + 1) / 4 by omega]
    split_ifs <;> simp_all

private theorem oddClosed_even (n : ℕ) : oddClosedBit (2 * n) = mersenneOddPart n := by
  obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
  · simp [oddClosedBit, show 2 * (2 * k) = 4 * k by omega]
  · simp [oddClosedBit, mersenne_odd_input,
      show 2 * (2 * k + 1) % 4 = 2 by omega, show 2 * (2 * k + 1) / 4 = k by omega]

private theorem oddClosed_odd (n : ℕ) :
    oddClosedBit (2 * n + 1) = if n % 2 = 0 then mersenneOddPart (n / 2) else false := by
  obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
  · simp [oddClosedBit, show (2 * (2 * k) + 1) % 4 = 1 by omega,
      show (2 * (2 * k) + 1) / 4 = k by omega]
  · simp [oddClosedBit, show (2 * (2 * k + 1) + 1) % 4 = 3 by omega]

private theorem tBit_even (n : ℕ) : tBit (2 * n) = false := by
  simp [tBit, power_odd]; omega

private theorem tBit_odd (n : ℕ) : tBit (2 * n + 1) = isPowTwo (n + 1) := by
  simp [tBit, show 2 * n + 1 + 1 = 2 * (n + 1) by omega, power_even]

private theorem jBit_even (n : ℕ) : jBit (2 * n) = jBit n := by simp [jBit]

private theorem jBit_odd (n : ℕ) :
    jBit (2 * n + 1) = if n % 2 = 0 then mersenneOddPart (n / 2) else false := by
  obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
  · simp [jBit, show (2 * (2 * k) + 1) % 4 = 1 by omega,
      show (2 * (2 * k) + 1) / 4 = k by omega]
  · simp [jBit, show (2 * (2 * k + 1) + 1) % 4 = 3 by omega]

private def fourHigh (n : ℕ) : Bool :=
  ((jBit n ^^ isPowTwo n) ^^ (decide (n = 2) ^^ decide (n = 1))) ^^ tBit n

private theorem fourHigh_eq (n : ℕ) :
    fourHigh n = ((decide (oddPart n = 1 ∧ n ≠ 2) ^^ jBit n) ^^
      (decide (oddPart n = n ∧ 3 ≤ oddPart n) && isPowTwo (oddPart n + 1))) := by
  by_cases h₁ : n = 1
  · subst n; simp [fourHigh, jBit, tBit, show oddPart 1 = 1 from oddPart_two_mul_add_one 0,
      show isPowTwo 1 = true by decide, show isPowTwo 2 = true by decide]
  by_cases h₂ : n = 2
  · subst n; simp [fourHigh, jBit, tBit, show oddPart 2 = 1 from
      (oddPart_two_mul 1).trans (oddPart_two_mul_add_one 0),
      show isPowTwo 2 = true by decide, show isPowTwo 3 = false by decide]
  have hp : decide (oddPart n = 1 ∧ n ≠ 2) = isPowTwo n := by
    simpa [h₂] using oddPart_eq_one n
  have ht : (decide (oddPart n = n ∧ 3 ≤ oddPart n) && isPowTwo (oddPart n + 1)) =
      tBit n := by
    obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
    · rw [tBit_even]
      apply Bool.eq_false_iff.mpr
      intro h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have := oddPart_odd (n := 2 * k) (by omega)
      omega
    · simp [tBit, show 3 ≤ 2 * k + 1 by omega]
  rw [ht, hp]
  simp only [fourHigh, h₁, h₂, decide_false, Bool.xor_false]
  rw [Bool.xor_comm (jBit n) (isPowTwo n)]

private theorem open_four (n : ℕ) :
    openMod4Formula (4 * n) = (isPowTwo n).toNat + 2 * (fourHigh n).toNat := by
  cases n with
  | zero => simp [openMod4Formula, fourHigh, jBit, tBit, show isPowTwo 0 = false by decide]
  | succ n =>
    unfold openMod4Formula
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      show 4 * (n + 1) / 4 = n + 1 by omega]
    rw [fourHigh_eq]
    rfl

private theorem open_twice_odd (n : ℕ) :
    openMod4Formula (2 * (2 * n + 1)) =
      (decide (n = 0)).toNat +
        2 * ((oddClosedBit n ^^ tBit (2 * n + 1)) ^^ decide (n = 0)).toNat := by
  cases n with
  | zero => decide
  | succ n =>
    rw [openMod4Formula, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      show 2 * (2 * (n + 1) + 1) / 2 = 2 * (n + 1) + 1 by omega, ite_eq_right (by omega)]
    have h := oddClosed_high (n + 1)
    have he : closedMod4Formula (2 * (n + 1) + 1) =
        2 * (oddClosedBit (n + 1)).toNat := by
      unfold closedMod4Formula at h ⊢
      split_ifs at h ⊢ <;> omega
    rw [he, tBit_odd, show 2 * (n + 1) + 1 + 1 = 2 * (n + 1 + 1) by omega, power_even]
    cases oddClosedBit (n + 1) <;> cases isPowTwo (n + 1 + 1) <;> simp

private theorem open_odd (n : ℕ) : openMod4Formula (2 * n + 1) = closedMod4Formula (n + 1) := by
  simp [openMod4Formula, show (2 * n + 1 + 1) / 2 = n + 1 by omega]

private theorem open_odd_even (n : ℕ) :
    openMod4Formula (2 * (2 * n) + 1) =
      (decide (n = 0)).toNat + 2 * (oddClosedBit n).toNat := by
  cases n with
  | zero => decide
  | succ n =>
    rw [open_odd, closedMod4Formula, ite_eq_right (by omega), ite_eq_right (by omega)]
    unfold oddClosedBit
    rw [show (2 * (n + 1) + 1) / 2 = n + 1 by omega,
      show (2 * (n + 1) + 1) / 8 = (n + 1) / 4 by omega]
    split_ifs <;> simp_all

private theorem open_odd_odd (n : ℕ) :
    openMod4Formula (2 * (2 * n + 1) + 1) = 2 * (isPowTwo (n + 1)).toNat := by
  rw [open_odd, closedMod4Formula, ite_eq_right (by omega), ite_eq_left (by omega),
    show 2 * n + 1 + 1 = 2 * (n + 1) by omega, power_even]

/-- The indicator series for the middle term in the high bit at orders divisible by four. -/
noncomputable def jSeries : PowerSeries (ZMod 2) :=
  mk fun n => (jBit n).toNat

/-- The low bit of the open residue formula. -/
noncomputable def openLowFormulaSeries : PowerSeries (ZMod 2) :=
  mk fun n => ((openMod4Formula n % 2 : ℕ) : ZMod 2)

/-- The high bit of the open residue formula. -/
noncomputable def openHighFormulaSeries : PowerSeries (ZMod 2) :=
  mk fun n => ((openMod4Formula n / 2 : ℕ) : ZMod 2)

/-- The high bits at odd open orders, indexed by half-order. -/
noncomputable def openOddHighFormulaSeries : PowerSeries (ZMod 2) :=
  mk fun m => ((openMod4Formula (2 * m + 1) / 2 : ℕ) : ZMod 2)

/-- The high bits at even open orders, indexed by half-order. -/
noncomputable def openEvenHighFormulaSeries : PowerSeries (ZMod 2) :=
  mk fun m => ((openMod4Formula (2 * m) / 2 : ℕ) : ZMod 2)

private theorem coeff_sq (f : S) (n : ℕ) :
    coeff n (f ^ 2) = if 2 ∣ n then coeff (n / 2) f else 0 := by
  have h := FiniteField.PowerSeries.expand_card f
  simp only [ZMod.card] at h
  rw [← h, coeff_expand]

private theorem coeff_shift (f : S) (n : ℕ) :
    coeff n (X * f) = if n = 0 then 0 else coeff (n - 1) f := by
  cases n <;> simp [mul_comm X, coeff_succ_mul_X]

private theorem cast_bit (b : Bool) : (b.toNat : F) = if b then 1 else 0 := by
  cases b <;> rfl

private theorem cast_xor (a b : Bool) : ((a ^^ b).toNat : F) = a.toNat + b.toNat := by
  cases a <;> cases b <;> decide

private theorem bit_lt_two (b : Bool) : b.toNat < 2 := by cases b <;> decide

private theorem low_bit (n : ℕ) : openMod4Formula n % 2 = (isPowTwo n).toNat := by
  obtain ⟨k, rfl | rfl | rfl | rfl⟩ :
      ∃ k, n = 4 * k ∨ n = 2 * (2 * k + 1) ∨
        n = 2 * (2 * k) + 1 ∨ n = 2 * (2 * k + 1) + 1 :=
    ⟨n / 4, by omega⟩
  · rw [open_four, show 4 * k = 2 * (2 * k) by omega, power_even, power_even]
    have := bit_lt_two (isPowTwo k)
    omega
  · rw [open_twice_odd, power_even, power_odd]
    have := bit_lt_two (decide (k = 0))
    omega
  · simp only [open_odd_even, power_odd, Nat.mul_eq_zero, OfNat.ofNat_ne_zero, false_or]
    have := bit_lt_two (decide (k = 0))
    omega
  · rw [open_odd_odd, power_odd]
    simp

theorem openLowFormulaSeries_eq_uSeries : openLowFormulaSeries = uSeries := by
  ext n
  simp [openLowFormulaSeries, low_bit, cast_bit, uSeries]

theorem openLowFormulaSeries_sq_add_self :
    openLowFormulaSeries ^ 2 + openLowFormulaSeries = X := by
  rw [openLowFormulaSeries_eq_uSeries, uSeries_sq_add_self]

private theorem parity_series (f a b : S)
    (he : ∀ n, coeff (2 * n) f = coeff n a) (ho : ∀ n, coeff (2 * n + 1) f = coeff n b) :
    f = a ^ 2 + X * b ^ 2 := by
  ext n
  obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
  · rw [he]
    cases k with
    | zero => simp
    | succ k =>
      simp [coeff_sq, coeff_shift, show ¬ 2 ∣ 2 * (k + 1) - 1 by omega]
  · rw [ho]
    simp [coeff_sq, show ¬ 2 ∣ 2 * k + 1 by omega]

private theorem two_eq_zero {R : Type*} [Semiring R] [Algebra F R] : (2 : R) = 0 := by
  simpa only [map_ofNat, map_zero] using
    congrArg (algebraMap F R) (CharTwo.two_eq_zero : (2 : F) = 0)

private theorem series_two : (2 : S) = 0 := by
  simpa only [map_ofNat, map_zero] using
    congrArg (C (R := F)) (CharTwo.two_eq_zero : (2 : F) = 0)

theorem jSeries_sq_add_self : jSeries ^ 2 + jSeries = X * dSeries ^ 4 := by
  have h : jSeries = jSeries ^ 2 + X * (dSeries ^ 2) ^ 2 := by
    apply parity_series
    · intro n
      simp [jSeries, jBit_even]
    · intro n
      by_cases hn : n % 2 = 0 <;>
        simp [jSeries, jBit_odd, coeff_sq, dSeries, Nat.dvd_iff_mod_eq_zero, cast_bit, hn]
  calc
    jSeries ^ 2 + jSeries = jSeries ^ 2 + (jSeries ^ 2 + X * (dSeries ^ 2) ^ 2) :=
      congrArg (jSeries ^ 2 + ·) h
    _ = _ := by rw [← add_assoc, ← two_mul, series_two, zero_mul, zero_add, ← pow_mul]

theorem openHighFormulaSeries_eq :
    openHighFormulaSeries = openEvenHighFormulaSeries ^ 2 + X * openOddHighFormulaSeries ^ 2 :=
  parity_series _ _ _ (by intro n; simp [openHighFormulaSeries, openEvenHighFormulaSeries])
    (by intro n; simp [openHighFormulaSeries, openOddHighFormulaSeries])

private theorem coeff_t_even (n : ℕ) : coeff (2 * n) tSeries = 0 := by
  have h := tBit_even n
  simp [tSeries, tBit] at *
  grind

private theorem coeff_t_odd (n : ℕ) :
    coeff (2 * n + 1) tSeries = ((isPowTwo (n + 1)).toNat : F) := by
  simp [tSeries, show 2 * n + 1 + 1 = 2 * (n + 1) by omega, power_even, cast_bit]

private theorem coeff_closed (n : ℕ) :
    coeff n closedOddFormulaSeries = ((oddClosedBit n).toNat : F) := by
  cases n with
  | zero => simp [closedOddFormulaSeries, oddClosedBit]
  | succ n => simp [closedOddFormulaSeries, oddClosed_high]

theorem openOddHighFormulaSeries_eq :
    openOddHighFormulaSeries = closedOddFormulaSeries ^ 2 + tSeries := by
  ext n
  obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
  · simp [openOddHighFormulaSeries, open_odd_even, coeff_sq, coeff_t_even, coeff_closed]
    congr 1
    have := bit_lt_two (decide (k = 0))
    omega
  · simp [openOddHighFormulaSeries, open_odd_odd, coeff_sq, coeff_t_odd,
      show ¬ 2 ∣ 2 * k + 1 by omega]

private noncomputable def fourSeries : S := jSeries + uSeries + X ^ 2 + X + tSeries

private theorem coeff_four (n : ℕ) : coeff n fourSeries = ((fourHigh n).toNat : F) := by
  simp only [fourSeries, fourHigh, cast_xor, map_add, jSeries, uSeries, tSeries, coeff_mk,
    coeff_X_pow, coeff_X]
  rw [cast_bit (decide (n = 2)), cast_bit (decide (n = 1)), cast_bit (tBit n)]
  simp [decide_eq_true_eq, tBit, cast_bit, add_assoc]

theorem openEvenHighFormulaSeries_eq :
    openEvenHighFormulaSeries = (jSeries + uSeries + X ^ 2 + X + tSeries) ^ 2 +
      X * (closedOddFormulaSeries + tSeries) ^ 2 := by
  change openEvenHighFormulaSeries = fourSeries ^ 2 + X * (closedOddFormulaSeries + tSeries) ^ 2
  apply parity_series
  · intro n
    rw [coeff_four]
    simp only [openEvenHighFormulaSeries, coeff_mk, show 2 * (2 * n) = 4 * n by omega, open_four]
    congr 1
    have := bit_lt_two (isPowTwo n)
    omega
  · intro n
    simp only [openEvenHighFormulaSeries, coeff_mk, open_twice_odd, map_add, coeff_closed,
      tBit_odd]
    have h (b : Bool) : ((decide (n = 0)).toNat + 2 * b.toNat) / 2 = b.toNat := by
      have := bit_lt_two (decide (n = 0))
      omega
    rw [h, cast_xor, cast_xor, cast_bit (decide (n = 0))]
    by_cases hn : n = 0
    · subst n
      simp [tSeries, show isPowTwo 1 = true by decide, add_assoc, CharTwo.add_self_eq_zero]
    · simp [tSeries, hn, show 1 ≤ n by omega, cast_bit]

section Kernel

set_option maxRecDepth 8192

private def atZero (n : ℕ) : Bool := decide (n = 0)

private def atOne (n : ℕ) : Bool := decide (n = 1)

private def nextPower (n : ℕ) : Bool := isPowTwo (n + 1)

private def evenMersenne (n : ℕ) : Bool :=
  if n % 2 = 0 then mersenneOddPart (n / 2) else false

private def interlace (a b : ℕ → Bool) (n : ℕ) : Bool :=
  if n % 2 = 0 then a (n / 2) else b (n / 2)

@[simp] private theorem interlace_even (a b : ℕ → Bool) (n : ℕ) :
    interlace a b (2 * n) = a n := by simp [interlace]

@[simp] private theorem interlace_odd (a b : ℕ → Bool) (n : ℕ) :
    interlace a b (2 * n + 1) = b n := by
  simp [interlace, show (2 * n + 1) / 2 = n by omega]

private theorem nextPower_even (n : ℕ) : nextPower (2 * n) = atZero n := power_odd n

private theorem nextPower_odd (n : ℕ) : nextPower (2 * n + 1) = nextPower n := by
  simpa only [nextPower, show 2 * n + 1 + 1 = 2 * (n + 1) by omega] using power_even (n + 1)

private theorem evenMersenne_even (n : ℕ) : evenMersenne (2 * n) = mersenneOddPart n := by
  simp [evenMersenne]

private theorem evenMersenne_odd (n : ℕ) : evenMersenne (2 * n + 1) = false := by
  simp [evenMersenne]

private theorem evenMersenne_xor_nextPower (n : ℕ) :
    (evenMersenne n ^^ nextPower n) = (mersenneOddPart n ^^ atZero n) := by
  obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
  · simp [evenMersenne_even, nextPower_even, atZero]
  · rw [nextPower_odd]
    simp [evenMersenne_odd, mersenne_odd_input, nextPower, atZero]

private theorem nextPower_xor_zero (n : ℕ) : (nextPower n ^^ atZero n) = tBit n := by
  cases n with
  | zero => decide
  | succ n => simp [nextPower, atZero, tBit]

private def secondHigh (n : ℕ) : Bool := oddClosedBit n ^^ tBit n

private def oddHigh : ℕ → Bool := interlace oddClosedBit nextPower

private def evenHigh : ℕ → Bool := interlace fourHigh secondHigh

private def fullHigh : ℕ → Bool := interlace evenHigh oddHigh

private theorem fullHigh_spec (n : ℕ) : (fullHigh n).toNat = openMod4Formula n / 2 := by
  obtain ⟨k, rfl | rfl | rfl | rfl⟩ :
      ∃ k, n = 2 * (2 * k) ∨ n = 2 * (2 * k + 1) ∨
        n = 2 * (2 * k) + 1 ∨ n = 2 * (2 * k + 1) + 1 := ⟨n / 4, by omega⟩
  · rw [fullHigh, interlace_even, evenHigh, interlace_even,
      show 2 * (2 * k) = 4 * k by omega, open_four]
    have := bit_lt_two (isPowTwo k)
    omega
  · simp only [fullHigh, evenHigh, interlace_even, interlace_odd, secondHigh, open_twice_odd,
      tBit_odd]
    rw [show ((oddClosedBit k ^^ isPowTwo (k + 1)) ^^ decide (k = 0)) =
        (oddClosedBit k ^^ tBit k) by
      rw [Bool.xor_assoc]
      exact congrArg (oddClosedBit k ^^ ·) (nextPower_xor_zero k)]
    have := bit_lt_two (decide (k = 0))
    omega
  · simp only [fullHigh, oddHigh, interlace_odd, interlace_even, open_odd_even]
    have := bit_lt_two (decide (k = 0))
    omega
  · simp [fullHigh, oddHigh, open_odd_odd, nextPower]

private def lowState : Fin 3 → ℕ → Bool :=
  ![isPowTwo, atZero, fun _ => false]

private def highState : Fin 15 → ℕ → Bool :=
  ![fullHigh, evenHigh, oddHigh, fourHigh, secondHigh, oddClosedBit, nextPower,
    fun n => (jBit n ^^ isPowTwo n) ^^ atOne n, fun n => mersenneOddPart n ^^ atZero n,
    mersenneOddPart, evenMersenne, atZero, fun n => jBit n ^^ isPowTwo n,
    fun _ => false, fun n => evenMersenne n ^^ atZero n]

private def lowStep : Fin 3 → Fin 2 → Fin 3 :=
  ![![0, 1], ![1, 2], ![2, 2]]

-- Each row lists the even and odd sections of the corresponding high-bit state.
private def highStep : Fin 15 → Fin 2 → Fin 15 :=
  ![![1, 2], ![3, 4], ![5, 6], ![7, 8], ![9, 8], ![9, 10], ![11, 6], ![12, 10],
    ![8, 6], ![9, 6], ![9, 13], ![11, 13], ![12, 14], ![13, 13], ![8, 13]]

private theorem low_step (i : Fin 3) (b : Fin 2) (n : ℕ) :
    lowState i (2 * n + b.val) = lowState (lowStep i b) n := by
  fin_cases i <;> fin_cases b <;>
    simp [lowState, lowStep, power_even, power_odd, atZero]

private theorem high_step (i : Fin 15) (b : Fin 2) (n : ℕ) :
    highState i (2 * n + b.val) = highState (highStep i b) n := by
  have h1 : 2 * n ≠ 1 := by omega
  have h2 : (2 * n = 2) ↔ n = 1 := by omega
  have h2' : 2 * n + 1 ≠ 2 := by omega
  have h := evenMersenne_xor_nextPower n
  simp only [atZero, nextPower] at h
  fin_cases i <;> fin_cases b <;>
    simp [highState, highStep, fullHigh, evenHigh, oddHigh, fourHigh, secondHigh,
      jBit_even, jBit_odd, power_even, power_odd, h1, h2, h2', atZero, atOne,
      oddClosed_even, oddClosed_odd, tBit_even, tBit_odd, mersenne_odd_input,
      nextPower_even, nextPower_odd, evenMersenne_even, evenMersenne_odd] <;>
    grind [evenMersenne, nextPower]

private def jointPair : Fin 18 → Fin 3 × Fin 15 :=
  ![(0, 0), (0, 1), (1, 2), (0, 3), (1, 4), (1, 5), (2, 6), (0, 7), (1, 8),
    (1, 9), (2, 8), (2, 10), (2, 11), (0, 12), (1, 10), (2, 9), (2, 13), (1, 14)]

private def jointState (i : Fin 18) (n : ℕ) : ℕ :=
  (lowState (jointPair i).1 n).toNat + 2 * (highState (jointPair i).2 n).toNat

private def jointStep : Fin 18 → Fin 2 → Fin 18 :=
  ![![1, 2], ![3, 4], ![5, 6], ![7, 8], ![9, 10], ![9, 11], ![12, 6], ![13, 14],
    ![8, 6], ![9, 6], ![10, 6], ![15, 16], ![12, 16], ![13, 17], ![9, 16],
    ![15, 6], ![16, 16], ![8, 16]]

private theorem joint_step (i : Fin 18) (b : Fin 2) (n : ℕ) :
    jointState i (2 * n + b.val) = jointState (jointStep i b) n := by
  have h : ∀ i b, jointPair (jointStep i b) =
      (lowStep (jointPair i).1 b, highStep (jointPair i).2 b) := by decide
  simp only [jointState, low_step, high_step, h]

private def readBits {m : ℕ} (step : Fin m → Fin 2 → Fin m) (i : Fin m) :
    ℕ → ℕ → Fin m
  | 0, _ => i
  | k + 1, r => readBits step (step i ⟨r % 2, Nat.mod_lt _ (by decide)⟩) k (r / 2)

private theorem readBits_spec {m : ℕ} (state : Fin m → ℕ → ℕ)
    (step : Fin m → Fin 2 → Fin m)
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

private theorem kernel_eq_image {m : ℕ} (state : Fin m → ℕ → ℕ)
    (step : Fin m → Fin 2 → Fin m)
    (hs : ∀ i b n, state i (2 * n + b.val) = state (step i b) n)
    (start : Fin m) (s : Finset (Fin m)) (hstart : start ∈ s)
    (hclosed : ∀ i ∈ s, ∀ b, step i b ∈ s)
    (hreach : ∀ i ∈ s, ∃ k : Fin 6, ∃ r : Fin (2 ^ k.val), readBits step start k r = i) :
    twoKernel (state start) = state '' (s : Set (Fin m)) := by
  have mem (i : Fin m) (hi : i ∈ s) (k r : ℕ) : readBits step i k r ∈ s := by
    induction k generalizing i r with
    | zero => exact hi
    | succ k ih => exact ih _ (hclosed i hi _) _
  ext g
  constructor
  · rintro ⟨k, r, hr, rfl⟩
    exact ⟨_, mem start hstart k r, funext fun n =>
      (readBits_spec state step hs start k r n hr).symm⟩
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨k, r, hr⟩ := hreach i hi
    exact ⟨k, r, r.isLt, funext fun n =>
      hr ▸ (readBits_spec state step hs start k r n r.isLt).symm⟩

private theorem state_injective {m : ℕ} (state : Fin m → ℕ → ℕ)
    (step : Fin m → Fin 2 → Fin m)
    (hs : ∀ i b n, state i (2 * n + b.val) = state (step i b) n)
    (out : Fin m → ℕ) (ho : ∀ i, state i 0 = out i)
    (hd : ∀ i j, i ≠ j →
      ∃ r : Fin 16, out (readBits step i 4 r) ≠ out (readBits step j 4 r)) :
    Function.Injective state := by
  intro i j h
  by_contra hij
  obtain ⟨r, hr⟩ := hd i j hij
  apply hr
  simpa only [← ho, ← readBits_spec state step hs _ 4 r 0 r.isLt] using
    congrFun h (2 ^ 4 * 0 + r)

private abbrev lowNat (i : Fin 3) (n : ℕ) : ℕ := (lowState i n).toNat

private abbrev highNat (i : Fin 15) (n : ℕ) : ℕ := (highState i n).toNat

private theorem low_nat_step (i : Fin 3) (b : Fin 2) (n : ℕ) :
    lowNat i (2 * n + b.val) = lowNat (lowStep i b) n :=
  congrArg Bool.toNat (low_step i b n)

private theorem high_nat_step (i : Fin 15) (b : Fin 2) (n : ℕ) :
    highNat i (2 * n + b.val) = highNat (highStep i b) n :=
  congrArg Bool.toNat (high_step i b n)

private theorem low_injective : Function.Injective lowNat := by
  apply state_injective _ _ low_nat_step ![0, 1, 0]
  · decide
  · decide

private def highOutput : Fin 15 → ℕ := ![0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1]

private theorem high_output (i : Fin 15) : highNat i 0 = highOutput i := by
  fin_cases i <;>
    simp [highNat, highState, highOutput, fullHigh, evenHigh, oddHigh, interlace, fourHigh,
      secondHigh, oddClosedBit, tBit, jBit, nextPower, evenMersenne, atZero, atOne,
      show isPowTwo 0 = false by decide, show isPowTwo 1 = true by decide]

private theorem high_injective : Function.Injective highNat := by
  exact state_injective _ _ high_nat_step highOutput high_output (by decide)

private theorem joint_injective : Function.Injective jointState := by
  apply state_injective _ _ joint_step
    (fun i => (![0, 1, 0] : Fin 3 → ℕ) (jointPair i).1 + 2 * highOutput (jointPair i).2)
  · have hl : ∀ i : Fin 3, lowNat i 0 = (![0, 1, 0] : Fin 3 → ℕ) i := by decide
    intro i
    change lowNat (jointPair i).1 0 + 2 * highNat (jointPair i).2 0 = _
    rw [hl, high_output]
  · decide

private theorem low_start : lowNat 0 = fun n => openMod4Formula n % 2 := by
  funext n
  exact (low_bit n).symm

private theorem high_start : highNat 0 = fun n => openMod4Formula n / 2 := funext fullHigh_spec

private theorem even_start : highNat 1 = fun n => openMod4Formula (2 * n) / 2 := by
  funext n
  change (evenHigh n).toNat = _
  simpa only [fullHigh, interlace_even] using fullHigh_spec (2 * n)

private theorem odd_start : highNat 2 = fun n => openMod4Formula (2 * n + 1) / 2 := by
  funext n
  change (oddHigh n).toNat = _
  simpa only [fullHigh, interlace_odd] using fullHigh_spec (2 * n + 1)

private theorem joint_start : jointState 0 = openMod4Formula := by
  funext n
  change lowNat 0 n + 2 * highNat 0 n = _
  rw [low_start, high_start]
  simp only
  omega

private theorem joint_kernel :
    twoKernel openMod4Formula = jointState '' (↑(Finset.univ : Finset (Fin 18)) : Set _) := by
  rw [← joint_start]
  exact kernel_eq_image _ _ joint_step 0 _ (by decide) (by decide) (by decide)

theorem openMod4Formula_twoKernel_finite : (twoKernel openMod4Formula).Finite := by
  rw [joint_kernel]
  exact (Finset.univ : Finset (Fin 18)).finite_toSet.image _

theorem openMod4Formula_twoKernel_ncard : (twoKernel openMod4Formula).ncard = 18 := by
  rw [joint_kernel, Set.ncard_image_of_injective _ joint_injective, Set.ncard_coe_finset]
  simp

theorem openLowBitFormula_twoKernel_ncard :
    (twoKernel (fun n => openMod4Formula n % 2)).ncard = 3 := by
  rw [← low_start, kernel_eq_image _ _ low_nat_step 0 Finset.univ
    (by decide) (by decide) (by decide),
    Set.ncard_image_of_injective _ low_injective, Set.ncard_coe_finset]
  simp

theorem openHighBitFormula_twoKernel_ncard :
    (twoKernel (fun n => openMod4Formula n / 2)).ncard = 15 := by
  rw [← high_start, kernel_eq_image _ _ high_nat_step 0 Finset.univ
    (by decide) (by decide) (by decide),
    Set.ncard_image_of_injective _ high_injective, Set.ncard_coe_finset]
  simp

theorem openOddHighFormula_twoKernel_ncard :
    (twoKernel (fun n => openMod4Formula (2 * n + 1) / 2)).ncard = 7 := by
  let s : Finset (Fin 15) := {2, 5, 6, 9, 10, 11, 13}
  rw [← odd_start, kernel_eq_image _ _ high_nat_step 2 s (by decide) (by decide) (by decide),
    Set.ncard_image_of_injective _ high_injective, Set.ncard_coe_finset]
  decide

theorem openEvenHighFormula_twoKernel_ncard :
    (twoKernel (fun n => openMod4Formula (2 * n) / 2)).ncard = 12 := by
  let s : Finset (Fin 15) := {1, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14}
  rw [← even_start, kernel_eq_image _ _ high_nat_step 1 s (by decide) (by decide) (by decide),
    Set.ncard_image_of_injective _ high_injective, Set.ncard_coe_finset]
  decide

end Kernel

section Support

/-- The number of positive orders through the cutoff with nonzero open residue. -/
def openMod4FormulaSupportCount (X : ℕ) : ℕ :=
  ((Finset.Icc 1 X).filter fun n => openMod4Formula n % 4 ≠ 0).card

private theorem mersenne_of_power {j : ℕ} (h : isPowTwo j = true) :
    mersenneOddPart j = true := by
  obtain ⟨a, rfl⟩ := (isPowTwo_iff _).mp h
  exact (mersenneOddPart_iff _).mpr ⟨a, 1, by decide, by simp⟩

private theorem bounded_mersenne {X j : ℕ} (hj : j ≤ X + 1) (hd : mersenneOddPart j = true) :
    ∃ a b : Fin (Nat.log 2 X + 2), j = 2 ^ a.val * (2 ^ b.val - 1) := by
  obtain ⟨a, b, hb, h⟩ := (mersenneOddPart_iff _).mp hd
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  have hp₁ := Nat.two_pow_pos a
  have hp₂ := Nat.two_pow_pos c
  rw [pow_succ] at h
  have h₁ := Nat.le_mul_of_pos_right (2 ^ a) (show 0 < 2 ^ c * 2 - 1 by omega)
  have h₂ := Nat.le_mul_of_pos_left (2 ^ c * 2 - 1) hp₁
  have hl : X + 1 ≤ 2 ^ (Nat.log 2 X + 1) :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) X
  have la := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (show 2 ^ a ≤ 2 ^ (Nat.log 2 X + 1) by omega)
  have lc : c ≤ Nat.log 2 X := by
    have hlt : 2 ^ c < 2 ^ (Nat.log 2 X + 1) := by
      by_contra! hge
      have hpow : 2 ≤ 2 ^ (Nat.log 2 X + 1) := by
        simpa using Nat.pow_le_pow_right (by decide : 0 < 2)
          (show 1 ≤ Nat.log 2 X + 1 by omega)
      omega
    exact Nat.lt_succ_iff.mp ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt)
  exact ⟨⟨a, by omega⟩, ⟨c + 1, by omega⟩, by simpa only [pow_succ] using h⟩

private def shiftedCover (X q : ℕ) : Finset ℕ :=
  let L := Nat.log 2 X + 2
  Finset.univ.image fun i : Fin L × Fin L × Fin 2 × Fin q =>
    q * (2 ^ i.1.val * (2 ^ i.2.1.val - 1) - i.2.2.1.val) + i.2.2.2.val

private theorem mem_shiftedCover {X n q c : ℕ} (hn : n ≤ X) (hq : q ≠ 0) (hc : c < 2)
    (hd : mersenneOddPart (n / q + c) = true) : n ∈ shiftedCover X q := by
  obtain ⟨a, b, he⟩ := bounded_mersenne (show n / q + c ≤ X + 1 by
    have := Nat.div_le_self n q
    omega) hd
  apply Finset.mem_image.mpr
  refine ⟨(a, b, ⟨c, hc⟩, ⟨n % q, Nat.mod_lt _ (Nat.pos_of_ne_zero hq)⟩),
    Finset.mem_univ _, ?_⟩
  dsimp
  rw [← he, Nat.add_sub_cancel]
  exact Nat.div_add_mod n q

private theorem shiftedCover_card (X q : ℕ) :
    (shiftedCover X q).card ≤ 2 * q * (Nat.log 2 X + 2) ^ 2 := by
  refine Finset.card_image_le.trans ?_
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  exact le_of_eq (by ring)

-- The three exponents encode the odd Mersenne core and the two trailing-zero counts.
private def cubicIndex (a b c : ℕ) : ℕ := 4 * (2 ^ c * (4 * (2 ^ a * (2 ^ b - 1)) + 1))

private def cubicCover (X : ℕ) : Finset ℕ :=
  let L := Nat.log 2 X + 2
  Finset.univ.image fun i : Fin L × Fin L × Fin L => cubicIndex i.1 i.2.1 i.2.2

private theorem mem_cubicCover {X k : ℕ} (hk : 4 * k ≤ X) (hj : jBit k = true) :
    4 * k ∈ cubicCover X := by
  have hne : k ≠ 0 := by
    rintro rfl
    simp [jBit] at hj
  obtain ⟨c, h⟩ := eq_pow_two_mul_oddPart hne
  simp only [jBit, Bool.and_eq_true, decide_eq_true_eq] at hj
  have hpos : 0 < oddPart k := by have := oddPart_odd hne; omega
  have hpow : 2 ^ c ≤ k := by rw [h]; exact Nat.le_mul_of_pos_right _ hpos
  have ho : oddPart k ≤ k := by
    conv_rhs => rw [h]
    exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  have lc := Nat.le_log_of_pow_le (by decide : 1 < 2) (show 2 ^ c ≤ X by omega)
  obtain ⟨a, b, he⟩ := bounded_mersenne (show oddPart k / 4 ≤ X + 1 by omega) hj.2
  have ht : oddPart k = 4 * (2 ^ a.val * (2 ^ b.val - 1)) + 1 := by omega
  exact Finset.mem_image.mpr ⟨(a, b, ⟨c, by omega⟩), Finset.mem_univ _,
    by simp only [cubicIndex, ← ht, ← h]⟩

private theorem closedBit_support {k : ℕ} (h : oddClosedBit k = true) :
    mersenneOddPart (k / 4) = true ∨ mersenneOddPart (k / 4 + 1) = true := by
  unfold oddClosedBit at h
  split at h
  · exact Or.inl h
  · rw [Bool.and_eq_true] at h
    exact Or.inr (mersenne_of_power h.2)

private theorem nonzero_cover {X n : ℕ} (hX : n ≤ X) (h : openMod4Formula n % 4 ≠ 0) :
    n ∈ (shiftedCover X 16 ∪ shiftedCover X 4) ∪ cubicCover X := by
  have h4 {c : ℕ} (hc : c < 2) (hd : mersenneOddPart (n / 4 + c) = true) :
      n ∈ (shiftedCover X 16 ∪ shiftedCover X 4) ∪ cubicCover X :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (mem_shiftedCover hX (by decide) hc hd))
  have h16 {c : ℕ} (hc : c < 2) (hd : mersenneOddPart (n / 16 + c) = true) :
      n ∈ (shiftedCover X 16 ∪ shiftedCover X 4) ∪ cubicCover X :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (mem_shiftedCover hX (by decide) hc hd))
  have hk (k : ℕ) (he : k = n / 4) (hb : oddClosedBit k = true) :
      n ∈ (shiftedCover X 16 ∪ shiftedCover X 4) ∪ cubicCover X := by
    have he' : k / 4 = n / 16 := by omega
    rcases closedBit_support hb with hm | hm
    · exact h16 (c := 0) (by decide) (by simpa [← he'] using hm)
    · exact h16 (c := 1) (by decide) (he' ▸ hm)
  have hp (k : ℕ) (he : k = n / 4) (hb : nextPower k = true) :
      n ∈ (shiftedCover X 16 ∪ shiftedCover X 4) ∪ cubicCover X :=
    h4 (c := 1) (by decide) (he ▸ mersenne_of_power hb)
  obtain ⟨k, rfl | rfl | rfl | rfl⟩ :
      ∃ k, n = 4 * k ∨ n = 2 * (2 * k + 1) ∨
        n = 2 * (2 * k) + 1 ∨ n = 2 * (2 * k + 1) + 1 := ⟨n / 4, by omega⟩
  · by_cases hj : jBit k = true
    · exact Finset.mem_union_right _ (mem_cubicCover hX hj)
    by_cases hh : isPowTwo k = true
    · exact h4 (c := 0) (by decide) (by simpa using mersenne_of_power hh)
    by_cases ht : tBit k = true
    · exact hp k (by omega) ((Bool.and_eq_true_iff.mp ht).2)
    exfalso
    have h₁ : k ≠ 1 := by rintro rfl; contradiction
    have h₂ : k ≠ 2 := by rintro rfl; contradiction
    apply h
    simp [open_four, fourHigh, Bool.eq_false_iff.mpr hj, Bool.eq_false_iff.mpr hh,
      Bool.eq_false_iff.mpr ht, h₁, h₂]
  · by_cases hp' : nextPower k = true
    · exact hp k (by omega) hp'
    have h₀ : k ≠ 0 := by rintro rfl; contradiction
    have hb : oddClosedBit k = true := by
      by_contra! hf
      apply h
      simp [open_twice_odd, h₀, Bool.eq_false_iff.mpr hf, tBit_odd,
        show isPowTwo (k + 1) = false from Bool.eq_false_iff.mpr hp']
    exact hk k (by omega) hb
  · by_cases h₀ : k = 0
    · subst k
      exact hp 0 (by decide) (by decide)
    have hb : oddClosedBit k = true := by
      by_contra! hf
      apply h
      simp [open_odd_even, h₀, Bool.eq_false_iff.mpr hf]
    exact hk k (by omega) hb
  · have hb : nextPower k = true := by
      by_contra! hf
      apply h
      simp [open_odd_odd, show isPowTwo (k + 1) = false from Bool.eq_false_iff.mpr hf]
    exact hp k (by omega) hb

theorem openMod4FormulaSupportCount_le (X : ℕ) :
    openMod4FormulaSupportCount X ≤ 64 * (Nat.log 2 X + 2) ^ 3 := by
  let L := Nat.log 2 X + 2
  have h1 : 1 ≤ L := by dsimp [L]; omega
  have hc : (cubicCover X).card ≤ L ^ 3 := by
    refine Finset.card_image_le.trans ?_
    simp [L, pow_succ, mul_assoc]
  calc
    _ ≤ ((shiftedCover X 16 ∪ shiftedCover X 4) ∪ cubicCover X).card := by
      apply Finset.card_le_card
      intro n hn
      obtain ⟨hn, hs⟩ := Finset.mem_filter.mp hn
      exact nonzero_cover (Finset.mem_Icc.mp hn).2 hs
    _ ≤ ((shiftedCover X 16).card + (shiftedCover X 4).card) + (cubicCover X).card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    _ ≤ 40 * L ^ 2 + L ^ 3 := by
      have h₁ := shiftedCover_card X 16
      have h₂ := shiftedCover_card X 4
      change (shiftedCover X 16).card ≤ 2 * 16 * L ^ 2 at h₁
      change (shiftedCover X 4).card ≤ 2 * 4 * L ^ 2 at h₂
      omega
    _ ≤ 64 * L ^ 3 := by
      have h₂ : L ^ 2 ≤ L ^ 3 := Nat.pow_le_pow_right h1 (by decide)
      omega

private theorem cubicIndex_injective {a b c a' b' c' : ℕ} (hb : 0 < b) (hb' : 0 < b')
    (he : cubicIndex a b c = cubicIndex a' b' c') : a = a' ∧ b = b' ∧ c = c' := by
  have hs : 2 ^ c * (4 * (2 ^ a * (2 ^ b - 1)) + 1) =
      2 ^ c' * (4 * (2 ^ a' * (2 ^ b' - 1)) + 1) := by
    unfold cubicIndex at he
    omega
  have ht (j : ℕ) : oddPart (4 * j + 1) = 4 * j + 1 :=
    oddPart_odd_input _ (by omega)
  have hj := congrArg oddPart hs
  simp only [oddPart_pow_mul, ht] at hj
  have he' : 2 ^ a * (2 ^ b - 1) = 2 ^ a' * (2 ^ b' - 1) := by omega
  have ho (r : ℕ) (hr : 0 < r) : oddPart (2 ^ r - 1) = 2 ^ r - 1 := by
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    rw [pow_succ]
    apply oddPart_odd_input
    have := Nat.two_pow_pos s
    omega
  have hbb := congrArg oddPart he'
  simp only [oddPart_pow_mul, ho b hb, ho b' hb'] at hbb
  have hbEq : b = b' := by
    apply (Nat.pow_right_injective (by decide : 1 < 2))
    change 2 ^ b = 2 ^ b'
    have := Nat.two_pow_pos b
    have := Nat.two_pow_pos b'
    omega
  subst b'
  have hp : 0 < 2 ^ b - 1 := by have := Nat.one_lt_pow hb.ne' (by decide : 1 < 2); omega
  have ha : a = a' := (Nat.pow_right_injective (by decide : 1 < 2))
    (Nat.eq_of_mul_eq_mul_right hp he')
  subst a'
  have hc : c = c' := (Nat.pow_right_injective (by decide : 1 < 2))
    (Nat.eq_of_mul_eq_mul_right (by omega) hs)
  exact ⟨rfl, rfl, hc⟩

private theorem cubicIndex_nonzero (a b c : ℕ) (hb : 0 < b) (hc : 0 < c) :
    openMod4Formula (cubicIndex a b c) % 4 ≠ 0 := by
  let j := 2 ^ a * (2 ^ b - 1)
  let h := 2 ^ c * (4 * j + 1)
  have hd : mersenneOddPart j = true := (mersenneOddPart_iff _).mpr ⟨a, b, hb, rfl⟩
  have hj : 0 < j := by
    dsimp [j]
    have := Nat.one_lt_pow hb.ne' (by decide : 1 < 2)
    exact Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  have ht : oddPart h = 4 * j + 1 := by
    dsimp [h]
    rw [oddPart_pow_mul]
    exact oddPart_odd_input _ (by omega)
  have he : 0 < h := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  have hn : h % 2 = 0 := by
    obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
    dsimp [h]
    rw [pow_succ', Nat.mul_assoc]
    omega
  have hh : oddPart h ≠ h := by omega
  have hp : isPowTwo h = false := by rw [← oddPart_eq_one]; simp [ht, show j ≠ 0 by omega]
  change openMod4Formula (4 * h) % 4 ≠ 0
  rw [open_four, fourHigh_eq]
  simp [jBit, ht, hd, hp, show j ≠ 0 by omega,
    show (4 * j + 1) / 4 = j by omega, show 4 * j + 1 ≠ h by omega]

theorem openMod4FormulaSupportCount_ge (X : ℕ) :
    (Nat.log 2 X / 4 - 2) ^ 3 ≤ openMod4FormulaSupportCount X := by
  let L := Nat.log 2 X / 4 - 2
  let f : Fin L × Fin L × Fin L → ℕ := fun i => cubicIndex (i.1 + 1) (i.2.1 + 1) (i.2.2 + 1)
  have hf : Function.Injective f := by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
    change cubicIndex (a.val + 1) (b.val + 1) (c.val + 1) =
      cubicIndex (a'.val + 1) (b'.val + 1) (c'.val + 1) at h
    obtain ⟨ha, hb, hc⟩ := cubicIndex_injective (by omega) (by omega) h
    congr 1
    · exact Fin.ext (by omega)
    · exact Prod.ext (Fin.ext (Nat.add_right_cancel hb)) (Fin.ext (Nat.add_right_cancel hc))
  calc
    _ = (Finset.univ.image f).card := by
      rw [Finset.card_image_of_injective _ hf]
      simp [L, pow_succ, mul_assoc]
    _ ≤ _ := by
      apply Finset.card_le_card
      intro n hn
      obtain ⟨⟨i, j, k⟩, _, rfl⟩ := Finset.mem_image.mp hn
      let a := i.val + 1
      let b := j.val + 1
      let c := k.val + 1
      change cubicIndex a b c ∈ _
      have hpos : 0 < cubicIndex a b c := by
        unfold cubicIndex
        positivity
      have hlog : c + a + b + 4 ≤ Nat.log 2 X := by
        have := i.isLt
        have := j.isLt
        have := k.isLt
        dsimp [a, b, c, L] at *
        omega
      have hlt : cubicIndex a b c ≤ 2 ^ (c + a + b + 4) := by
        have h₁ : 2 ^ a * (2 ^ b - 1) < 2 ^ a * 2 ^ b :=
          Nat.mul_lt_mul_of_pos_left (by have := Nat.two_pow_pos b; omega) (Nat.two_pow_pos a)
        have h₂ : 4 * (2 ^ a * (2 ^ b - 1)) + 1 ≤ 4 * (2 ^ a * 2 ^ b) := by omega
        unfold cubicIndex
        calc
          _ ≤ 4 * (2 ^ c * (4 * (2 ^ a * 2 ^ b))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h₂)
          _ = _ := by simp only [pow_add]; ring
      have hX : X ≠ 0 := by rintro rfl; simp at hlog
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨hpos, hlt.trans (Nat.pow_le_of_le_log hX hlog)⟩,
        cubicIndex_nonzero a b c (by dsimp [b]; omega)
          (by dsimp [c]; omega)⟩

open Filter Topology

theorem openMod4Formula_density_zero :
    Tendsto (fun X : ℕ => (openMod4FormulaSupportCount X : ℝ) / X) atTop (𝓝 0) := by
  have ht : Tendsto (fun X : ℕ => Nat.log 2 X + 2) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (2 ^ b)] with X hX
    have := Nat.le_log_of_pow_le (by decide : 1 < 2) hX
    omega
  have hlim := (tendsto_pow_const_div_const_pow_of_one_lt 3 (by norm_num : (1 : ℝ) < 2)).comp ht
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ (by
    simpa using hlim.const_mul 256)
  filter_upwards [eventually_ge_atTop 1] with X hX
  have hp : (2 : ℝ) ^ Nat.log 2 X ≤ X := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : X ≠ 0)
  have hb : (openMod4FormulaSupportCount X : ℝ) ≤ 64 * ((Nat.log 2 X : ℝ) + 2) ^ 3 := by
    exact_mod_cast openMod4FormulaSupportCount_le X
  rw [pow_add]
  calc
    _ ≤ 64 * ((Nat.log 2 X : ℝ) + 2) ^ 3 / 2 ^ Nat.log 2 X :=
      div_le_div₀ (by positivity) hb (by positivity) hp
    _ = _ := by ring

end Support

section PolynomialEquations

private theorem xt_eq : X * tSeries = X + uSeries := by
  ext n
  obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
  · cases k with
    | zero => simp [uSeries, show isPowTwo 0 = false by decide]
    | succ k =>
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, mul_comm X, coeff_succ_mul_X,
        coeff_t_odd]
      simp [uSeries, power_even, cast_bit, show 2 * k + 1 + 1 = 2 * (k + 1) by omega,
        coeff_X, show 2 * (k + 1) ≠ 1 by omega]
  · cases k with
    | zero =>
      simp [tSeries, uSeries, show isPowTwo 1 = true by decide,
        CharTwo.add_self_eq_zero]
    | succ k =>
      simp [coeff_t_even, uSeries, power_odd, coeff_X]

private theorem closed_rewrite : closedOddFormulaSeries = (1 + X) * dSeries + uSeries := by
  grind only [series_two, closedOddFormulaSeries_eq, dSeries_sq_add_self, tSeries_eq, xt_eq]

private theorem series_t_sq : X * tSeries ^ 2 = tSeries + X := by
  grind only [series_two, tSeries_eq]

private def cOdd {R : Type*} [CommRing R] (x : R) : R := 1 + x ^ 2

private def cEven {R : Type*} [CommRing R] (x : R) : R := x ^ 3

private def cFull {R : Type*} [CommRing R] (x : R) : R := x ^ 5 + x ^ 6

private def asY {R : Type*} [CommRing R] (u d j : R) : R := j + 1 + u + u * d

private theorem asY_eq {R : Type*} [CommRing R] [CharP R 2] (x u d j t : R)
    (hu : u ^ 2 + u = x) (hd : d ^ 2 + d = t) (hj : j ^ 2 + j = x * d ^ 4)
    (ht : x * t = x + u) (htt : x * t ^ 2 = t + x) :
    asY u d j ^ 2 + asY u d j = u := by
  unfold asY
  grind only [CharTwo.two_eq_zero (R := R)]

private theorem odd_rewrite :
    openOddHighFormulaSeries = X + X ^ 2 + (1 + X) * uSeries + cOdd X * dSeries := by
  unfold cOdd
  grind only [series_two, openOddHighFormulaSeries_eq, closed_rewrite,
    dSeries_sq_add_self, uSeries_sq_add_self, xt_eq, series_t_sq]

private def additiveQuartic {R : Type*} [CommRing R] (q y : R) : R :=
  y ^ 4 + (1 + q) * y ^ 2 + q * y

private def quarticConstant {R : Type*} [CommRing R] (u t g l : R) : R :=
  let q := g ^ 2 + g
  let v := l ^ 2 + l + u + g ^ 2 * t
  v ^ 2 + q * v + q ^ 2 * t

private theorem artinSchreier_quartic {R : Type*} [CommRing R] [CharP R 2]
    (u t g l d y : R) (hd : d ^ 2 + d = t) (hy : y ^ 2 + y = u) :
    additiveQuartic (g ^ 2 + g) (l + g * d + y) + quarticConstant u t g l = 0 := by
  unfold additiveQuartic quarticConstant
  grind only [CharTwo.two_eq_zero (R := R)]

private theorem q_eq {R : Type*} [CommRing R] [CharP R 2] {u x : R} (c : R)
    (hu : u ^ 2 + u = x) : (c + u) ^ 2 + (c + u) = c ^ 2 + c + x := by
  grind only [CharTwo.two_eq_zero (R := R)]

private def scaledConst {R : Type*} [CommRing R] (x u g l : R) (k : ℕ) : R :=
  let q := g ^ 2 + g
  let v := l ^ 2 + x ^ k * l + x ^ (2 * k) * u + x ^ (2 * k - 1) * g ^ 2 * (x + u)
  v ^ 2 + x ^ (2 * k) * q * v + x ^ (4 * k - 1) * q ^ 2 * (x + u)

private def evenShift {R : Type*} [CommRing R] (x u : R) : R :=
  x + x ^ 3 + x ^ 5 + x ^ 6 + (1 + x ^ 3 + x ^ 4) * u

private def fullShift {R : Type*} [CommRing R] (x u : R) : R :=
  x + x ^ 2 + x ^ 4 + x ^ 8 + x ^ 9 + x ^ 12 + (1 + x ^ 3 + x ^ 5 + x ^ 6 + x ^ 7 + x ^ 9) * u

-- Coordinates of the scaled relative constants in the basis 1, U with U² + U = x.
private def evenConstRe {R : Type*} [CommRing R] (x : R) : R :=
  x ^ 24 + x ^ 22 + x ^ 20 + x ^ 19 + x ^ 16 + x ^ 15 + x ^ 14 + x ^ 13 + x ^ 9 +
    x ^ 8 + x ^ 5 + x ^ 4 + x ^ 2 + x

private def evenConstIm {R : Type*} [CommRing R] (x : R) : R :=
  x ^ 13 + x ^ 11 + x ^ 9 + x ^ 6 + x ^ 5 + x ^ 4 + 1

private def fullConstRe {R : Type*} [CommRing R] (x : R) : R :=
  x ^ 48 + x ^ 44 + x ^ 42 + x ^ 40 + x ^ 38 + x ^ 37 + x ^ 36 + x ^ 34 + x ^ 31 +
    x ^ 29 + x ^ 27 + x ^ 25 + x ^ 24 + x ^ 23 + x ^ 22 + x ^ 18 + x ^ 17 + x ^ 16 +
    x ^ 15 + x ^ 14 + x ^ 12 + x ^ 11 + x ^ 9 + x ^ 8 + x ^ 4 + x ^ 2 + x

private def fullConstIm {R : Type*} [CommRing R] (x : R) : R :=
  x ^ 27 + x ^ 25 + x ^ 22 + x ^ 20 + x ^ 19 + x ^ 17 + x ^ 16 + x ^ 15 +
    x ^ 14 + x ^ 12 + x ^ 9 + x ^ 8 + 1

private def evenConstNorm {R : Type*} [CommRing R] (x : R) : R :=
  x ^ 40 + x ^ 36 + x ^ 32 + x ^ 30 + x ^ 29 + x ^ 25 + x ^ 22 + x ^ 21 + x ^ 20 +
    x ^ 18 + x ^ 16 + x ^ 15 + x ^ 13 + x ^ 12 + x ^ 10 + x ^ 9 + x ^ 8 + x ^ 6 + x ^ 3

private def fullConstNorm {R : Type*} [CommRing R] (x : R) : R :=
  x ^ 80 + x ^ 72 + x ^ 68 + x ^ 64 + x ^ 60 + x ^ 59 + x ^ 58 + x ^ 57 + x ^ 56 +
    x ^ 55 + x ^ 54 + x ^ 51 + x ^ 50 + x ^ 49 + x ^ 46 + x ^ 43 + x ^ 41 + x ^ 40 +
    x ^ 36 + x ^ 33 + x ^ 31 + x ^ 28 + x ^ 24 + x ^ 21 + x ^ 19 + x ^ 17 + x ^ 13 +
    x ^ 11 + x ^ 9 + x ^ 8 + x ^ 6 + x ^ 5 + x ^ 4

private theorem evenConst_eq {R : Type*} [CommRing R] [CharP R 2] (x u : R)
    (h : u ^ 2 + u = x) :
    scaledConst x u (cEven x + u) (evenShift x u) 2 = evenConstRe x + evenConstIm x * u := by
  unfold scaledConst cEven evenShift evenConstRe evenConstIm
  grind only [CharTwo.two_eq_zero (R := R)]

private theorem fullConst_eq {R : Type*} [CommRing R] [CharP R 2] (x u : R)
    (h : u ^ 2 + u = x) :
    scaledConst x u (cFull x + u) (fullShift x u) 4 = fullConstRe x + fullConstIm x * u := by
  unfold scaledConst cFull fullShift fullConstRe fullConstIm
  grind only [CharTwo.two_eq_zero (R := R)]

private theorem evenConst_norm {R : Type*} [CommRing R] [CharP R 2] (x : R) :
    evenConstRe x ^ 2 + evenConstRe x * evenConstIm x + x * evenConstIm x ^ 2 =
      x ^ 8 * evenConstNorm x := by
  unfold evenConstRe evenConstIm evenConstNorm
  grind only [CharTwo.two_eq_zero (R := R)]

private theorem fullConst_norm {R : Type*} [CommRing R] [CharP R 2] (x : R) :
    fullConstRe x ^ 2 + fullConstRe x * fullConstIm x + x * fullConstIm x ^ 2 =
      x ^ 16 * fullConstNorm x := by
  unfold fullConstRe fullConstIm fullConstNorm
  grind only [CharTwo.two_eq_zero (R := R)]

private theorem norm_identity {R : Type*} [CommRing R] [CharP R 2] (x u v a b : R)
    (h : u ^ 2 + u = x) :
    (v + a + b * u) * (v + a + b * (u + 1)) =
      v ^ 2 + b * v + (a ^ 2 + a * b + x * b ^ 2) := by
  grind only [CharTwo.two_eq_zero (R := R)]

private abbrev P := Polynomial F
private abbrev PP := Polynomial P

/-- The primitive quartic for the high bit at odd orders. -/
noncomputable def openOddHighQuarticPoly : Polynomial (Polynomial (ZMod 2)) :=
  let x : P := Polynomial.X
  let z : PP := Polynomial.X
  Polynomial.C x * z ^ 4 + Polynomial.C (x ^ 5 + x ^ 2 + x + 1) * z ^ 2 +
    Polynomial.C (x ^ 4 + 1) * z + Polynomial.C (x ^ 9 + x ^ 6 + x ^ 2 + x)

/-- The primitive octic for the high bit at even orders, in quadratic norm form. -/
noncomputable def openEvenHighOcticPoly : Polynomial (Polynomial (ZMod 2)) :=
  let x : PP := Polynomial.C Polynomial.X
  let l := additiveQuartic (cEven x ^ 2 + cEven x + x) Polynomial.X
  x ^ 8 * l ^ 2 + evenConstIm x * l + evenConstNorm x

/-- The primitive octic for the full open high bit, in quadratic norm form. -/
noncomputable def openHighOcticPoly : Polynomial (Polynomial (ZMod 2)) :=
  let x : PP := Polynomial.C Polynomial.X
  let l := additiveQuartic (cFull x ^ 2 + cFull x + x) Polynomial.X
  x ^ 16 * l ^ 2 + fullConstIm x * l + fullConstNorm x

local instance : CharP S 2 :=
  charP_of_injective_ringHom (f := C (R := F))
    (fun _ _ h => by simpa using congrArg constantCoeff h) 2

private theorem even_scaled :
    X ^ 2 * (openEvenHighFormulaSeries + (cEven X + uSeries) * dSeries +
      asY uSeries dSeries jSeries) = evenShift X uSeries := by
  rw [openEvenHighFormulaSeries_eq, closed_rewrite]
  unfold asY evenShift cEven
  grind only [series_two, jSeries_sq_add_self, dSeries_sq_add_self,
    uSeries_sq_add_self, xt_eq, series_t_sq]

private theorem full_scaled :
    X ^ 4 * (openHighFormulaSeries + (cFull X + uSeries) * dSeries +
      asY uSeries dSeries jSeries) = fullShift X uSeries := by
  rw [openHighFormulaSeries_eq, openEvenHighFormulaSeries_eq, odd_rewrite, closed_rewrite]
  unfold asY fullShift cFull cOdd
  grind only [series_two, jSeries_sq_add_self, dSeries_sq_add_self,
    uSeries_sq_add_self, xt_eq, series_t_sq]

private theorem scaledConst_scale {R : Type*} [CommRing R] (x u t g l : R) {k : ℕ}
    (hk : 0 < k) (ht : x * t = x + u) :
    scaledConst x u g (x ^ k * l) k = x ^ (4 * k) * quarticConstant u t g l := by
  have h₂ : x ^ (2 * k - 1) * (x + u) = x ^ (2 * k) * t := by
    rw [← ht, ← mul_assoc, ← pow_succ, show 2 * k - 1 + 1 = 2 * k by omega]
  have h₄ : x ^ (4 * k - 1) * (x + u) = x ^ (4 * k) * t := by
    rw [← ht, ← mul_assoc, ← pow_succ, show 4 * k - 1 + 1 = 4 * k by omega]
  unfold scaledConst quarticConstant
  let A := (x ^ k * l) ^ 2 + x ^ k * (x ^ k * l) + x ^ (2 * k) * u
  change (A + x ^ (2 * k - 1) * g ^ 2 * (x + u)) ^ 2 +
    x ^ (2 * k) * (g ^ 2 + g) * (A + x ^ (2 * k - 1) * g ^ 2 * (x + u)) +
    x ^ (4 * k - 1) * (g ^ 2 + g) ^ 2 * (x + u) = _
  rw [mul_right_comm (x ^ (2 * k - 1)), h₂, mul_right_comm (x ^ (4 * k - 1)), h₄]
  unfold A
  rw [show 2 * k = k + k by omega, show 4 * k = k + k + (k + k) by omega]
  simp only [pow_add]
  ring

private theorem scaled_root (z c : S) {k : ℕ} (hk : 0 < k) :
    let g := c + uSeries
    let l := X ^ k * (z + g * dSeries + asY uSeries dSeries jSeries)
    X ^ (4 * k) * additiveQuartic (c ^ 2 + c + X) z + scaledConst X uSeries g l k = 0 := by
  dsimp
  rw [scaledConst_scale _ _ _ _ _ hk xt_eq, ← mul_add,
    ← q_eq c uSeries_sq_add_self]
  apply mul_eq_zero.mpr
  right
  have h := artinSchreier_quartic uSeries tSeries (c + uSeries)
    (z + (c + uSeries) * dSeries + asY uSeries dSeries jSeries) dSeries
    (asY uSeries dSeries jSeries) dSeries_sq_add_self
    (asY_eq _ _ _ _ _ uSeries_sq_add_self dSeries_sq_add_self jSeries_sq_add_self
      xt_eq series_t_sq)
  convert h using 2
  grind only [series_two]

private theorem norm_root {R : Type*} [CommRing R] [IsDomain R] [CharP R 2]
    (x u v a b n : R) (k : ℕ) (hx : x ≠ 0) (hu : u ^ 2 + u = x)
    (h : x ^ k * v + a + b * u = 0)
    (hn : a ^ 2 + a * b + x * b ^ 2 = x ^ k * n) :
    x ^ k * v ^ 2 + b * v + n = 0 := by
  have he := norm_identity x u (x ^ k * v) a b hu
  rw [h, zero_mul, hn] at he
  have hz : x ^ k * (x ^ k * v ^ 2 + b * v + n) = 0 := by
    calc
      _ = (x ^ k * v) ^ 2 + b * (x ^ k * v) + x ^ k * n := by ring
      _ = 0 := he.symm
  exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hx)

theorem openEvenHighOcticPoly_eval_openEvenHighFormulaSeries :
    Polynomial.eval₂ (Polynomial.coeToPowerSeries.ringHom (R := ZMod 2))
      openEvenHighFormulaSeries openEvenHighOcticPoly = 0 := by
  have h := scaled_root openEvenHighFormulaSeries (cEven X) (k := 2) (by decide)
  dsimp only at h
  rw [even_scaled, evenConst_eq X uSeries uSeries_sq_add_self, ← add_assoc] at h
  have hr := norm_root _ _ _ _ _ _ 8 X_ne_zero uSeries_sq_add_self h (evenConst_norm X)
  simpa only [openEvenHighOcticPoly, additiveQuartic, cEven, evenConstIm, evenConstNorm,
    Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_one,
    Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coe_X] using hr

theorem openHighOcticPoly_eval_openHighFormulaSeries :
    Polynomial.eval₂ (Polynomial.coeToPowerSeries.ringHom (R := ZMod 2))
      openHighFormulaSeries openHighOcticPoly = 0 := by
  have h := scaled_root openHighFormulaSeries (cFull X) (k := 4) (by decide)
  dsimp only at h
  rw [full_scaled, fullConst_eq X uSeries uSeries_sq_add_self, ← add_assoc] at h
  have hr := norm_root _ _ _ _ _ _ 16 X_ne_zero uSeries_sq_add_self h (fullConst_norm X)
  simpa only [openHighOcticPoly, additiveQuartic, cFull, fullConstIm, fullConstNorm,
    Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_one,
    Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coe_X] using hr

private def oddRelative {R : Type*} [CommRing R] (x u z : R) : R :=
  let w := z + x + x ^ 2 + (1 + x) * u
  x * (w ^ 2 + cOdd x * w) + cOdd x ^ 2 * (x + u)

private theorem oddNorm {R : Type*} [CommRing R] [CharP R 2] (x u z : R)
    (hu : u ^ 2 + u = x) :
    oddRelative x u z * oddRelative x (u + 1) z =
      x * (x * z ^ 4 + (x ^ 5 + x ^ 2 + x + 1) * z ^ 2 + (x ^ 4 + 1) * z +
        (x ^ 9 + x ^ 6 + x ^ 2 + x)) := by
  unfold oddRelative cOdd
  grind only [CharTwo.two_eq_zero (R := R)]

theorem openOddHighQuarticPoly_eval_openOddHighFormulaSeries :
    Polynomial.eval₂ (Polynomial.coeToPowerSeries.ringHom (R := ZMod 2))
      openOddHighFormulaSeries openOddHighQuarticPoly = 0 := by
  have h₀ : oddRelative X uSeries openOddHighFormulaSeries = 0 := by
    have he : openOddHighFormulaSeries + X + X ^ 2 + (1 + X) * uSeries = cOdd X * dSeries := by
      rw [odd_rewrite]
      grind only [series_two]
    unfold oddRelative
    rw [he, ← xt_eq]
    grind only [series_two, dSeries_sq_add_self]
  have h := oddNorm X uSeries openOddHighFormulaSeries uSeries_sq_add_self
  rw [h₀, zero_mul] at h
  have hr := (mul_eq_zero.mp h.symm).resolve_left X_ne_zero
  simpa only [openOddHighQuarticPoly, Polynomial.eval₂_add, Polynomial.eval₂_mul,
    Polynomial.eval₂_pow, Polynomial.eval₂_one, Polynomial.eval₂_C, Polynomial.eval₂_X,
    map_add, map_pow, map_one, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
    using hr

end PolynomialEquations

section Irreducibility

open Polynomial hiding X C X_ne_zero in
private theorem linearized_monic {R : Type*} [CommRing R] (q : R) :
    (additiveQuartic (Polynomial.C q) Polynomial.X).Monic := by
  unfold additiveQuartic
  rw [← Polynomial.C_1, ← Polynomial.C_add]
  monicity!

open Polynomial hiding X C X_ne_zero in
private theorem linearized_degree {R : Type*} [CommRing R] [Nontrivial R] (q : R) :
    (additiveQuartic (Polynomial.C q) Polynomial.X).natDegree = 4 := by
  unfold additiveQuartic
  rw [← Polynomial.C_1, ← Polynomial.C_add]
  compute_degree!

open Polynomial hiding X C X_ne_zero in
private theorem relative_quartic_monic {R : Type*} [Field R] (q c : R) :
    (additiveQuartic (Polynomial.C q) Polynomial.X + Polynomial.C c).Monic := by
  unfold additiveQuartic
  rw [← Polynomial.C_1, ← Polynomial.C_add]
  monicity!

open Polynomial hiding X C X_ne_zero in
private theorem relative_quartic_degree {R : Type*} [Field R] (q c : R) :
    (additiveQuartic (Polynomial.C q) Polynomial.X + Polynomial.C c).natDegree = 4 := by
  unfold additiveQuartic
  rw [← Polynomial.C_1, ← Polynomial.C_add]
  compute_degree!

open Polynomial hiding X C X_ne_zero in
private theorem octic_degree_coeff (q r n : P) (k : ℕ) (hk : 0 < k) (hr : r.eval 0 = 1) :
    let l : PP := additiveQuartic (Polynomial.C q) Polynomial.X
    let p := Polynomial.C (Polynomial.X ^ k) * l ^ 2 + Polynomial.C r * l + Polynomial.C n
    p.natDegree = 8 ∧ p.coeff 8 = Polynomial.X ^ k ∧ (p.coeff 4).eval 0 = 1 := by
  dsimp only
  let l : PP := additiveQuartic (Polynomial.C q) Polynomial.X
  let a := Polynomial.C (Polynomial.X ^ k) * l ^ 2
  let b := Polynomial.C r * l
  change (a + b + Polynomial.C n).natDegree = 8 ∧
    (a + b + Polynomial.C n).coeff 8 = Polynomial.X ^ k ∧
    ((a + b + Polynomial.C n).coeff 4).eval 0 = 1
  have hl : l.natDegree = 4 := linearized_degree q
  have hm : l.Monic := linearized_monic q
  have h₈ : a.natDegree = 8 := by
    dsimp only [a]
    rw [natDegree_C_mul (pow_ne_zero _ Polynomial.X_ne_zero), natDegree_pow, hl]
  have h₄ : b.natDegree ≤ 4 := by
    simpa only [b, natDegree_C, hl, zero_add] using
      (natDegree_mul_le (p := Polynomial.C r) (q := l))
  have ht : b.natDegree < a.natDegree := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_add_eq_left_of_natDegree_lt ht, h₈]
    rw [natDegree_add_eq_left_of_natDegree_lt ht, natDegree_C, h₈]
    decide
  · have hh : (l ^ 2).coeff 8 = 1 := by
      have hh := (hm.pow 2).coeff_natDegree
      rwa [natDegree_pow, hl] at hh
    have hz : l.coeff 8 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [coeff_add, coeff_add]
    dsimp only [a, b]
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, hh, hz, mul_one, mul_zero, add_zero]
    simp
  · have hh : l.coeff 4 = 1 := by simpa only [hl] using hm.coeff_natDegree
    rw [coeff_add, coeff_add]
    dsimp only [a, b]
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, hh, mul_one, eval_add, eval_add,
      eval_mul, eval_pow, eval_X, zero_pow hk.ne', zero_mul, zero_add, hr]
    simp

private theorem high_degree_coeff :
    openHighOcticPoly.natDegree = 8 ∧
      openHighOcticPoly.coeff 8 = Polynomial.X ^ 16 ∧
      (openHighOcticPoly.coeff 4).eval 0 = 1 := by
  let x : P := Polynomial.X
  let q := cFull x ^ 2 + cFull x + x
  let l : PP := additiveQuartic (Polynomial.C q) Polynomial.X
  have he : openHighOcticPoly =
      Polynomial.C (x ^ 16) * l ^ 2 + Polynomial.C (fullConstIm x) * l +
        Polynomial.C (fullConstNorm x) := by
    simp only [openHighOcticPoly, x, l, q, cFull, fullConstIm, fullConstNorm,
      ← map_pow, ← map_add, ← Polynomial.C_1]
  rw [he]
  exact octic_degree_coeff q (fullConstIm x) (fullConstNorm x)
    16 (by decide) (by simp [x, fullConstIm])

private theorem even_degree_coeff :
    openEvenHighOcticPoly.natDegree = 8 ∧
      openEvenHighOcticPoly.coeff 8 = Polynomial.X ^ 8 ∧
      (openEvenHighOcticPoly.coeff 4).eval 0 = 1 := by
  let x : P := Polynomial.X
  let q := cEven x ^ 2 + cEven x + x
  let l : PP := additiveQuartic (Polynomial.C q) Polynomial.X
  have he : openEvenHighOcticPoly =
      Polynomial.C (x ^ 8) * l ^ 2 + Polynomial.C (evenConstIm x) * l +
        Polynomial.C (evenConstNorm x) := by
    simp only [openEvenHighOcticPoly, x, l, q, cEven, evenConstIm, evenConstNorm,
      ← map_pow, ← map_add, ← Polynomial.C_1]
  rw [he]
  exact octic_degree_coeff q (evenConstIm x) (evenConstNorm x)
    8 (by decide) (by simp [x, evenConstIm])

theorem openHighOcticPoly_natDegree : openHighOcticPoly.natDegree = 8 := high_degree_coeff.1

theorem openEvenHighOcticPoly_natDegree : openEvenHighOcticPoly.natDegree = 8 :=
  even_degree_coeff.1

private theorem power_leading_primitive (p : PP) (i j k : ℕ)
    (hi : p.coeff i = Polynomial.X ^ k) (hj : (p.coeff j).eval 0 = 1) :
    p.IsPrimitive := by
  intro a ha
  have hd := (Polynomial.C_dvd_iff_dvd_coeff _ _).mp ha
  have h₁ := hd i
  rw [hi] at h₁
  by_contra hu
  have hx : Polynomial.X ∣ a := by
    by_contra hnd
    have h := Polynomial.irreducible_X.coprime_iff_not_dvd.mpr hnd
    exact hu ((h.pow_left (m := k)).isUnit_of_dvd' h₁ dvd_rfl)
  obtain ⟨g, hg⟩ := hx.trans (hd j)
  have h := congrArg (Polynomial.eval 0) hg
  simp [hj] at h

private theorem high_primitive : openHighOcticPoly.IsPrimitive :=
  power_leading_primitive _ 8 4 16 high_degree_coeff.2.1 high_degree_coeff.2.2

theorem openEvenHighOcticPoly_isPrimitive : openEvenHighOcticPoly.IsPrimitive :=
  power_leading_primitive _ 8 4 8 even_degree_coeff.2.1 even_degree_coeff.2.2

private abbrev K := RatFunc F

private noncomputable abbrev U : K := RatFunc.X

private noncomputable abbrev toRat : P →+* K := algebraMap P K

private theorem toRat_injective : Function.Injective toRat := IsFractionRing.injective P K

private theorem rational_poly_eq {p q r s : P} (hq : q ≠ 0) (hs : s ≠ 0)
    (h : (toRat p / toRat q) ^ 2 + toRat p / toRat q = toRat r / toRat s) :
    (p ^ 2 + p * q) * s = r * q ^ 2 := by
  have h₁ := (map_ne_zero_iff _ toRat_injective).mpr hq
  have h₂ := (map_ne_zero_iff _ toRat_injective).mpr hs
  apply toRat_injective
  simp only [map_mul, map_add, map_pow]
  field_simp [h₁, h₂] at h ⊢
  exact h

-- Comparing numerator and denominator at U = 1 rules out a simple pole.
private theorem noAS_pole {r : P} (hr : r.eval 1 ≠ 0) (z : K) :
    z ^ 2 + z ≠ toRat r / (U + 1) := by
  let p := z.num
  let q := z.denom
  let s : P := Polynomial.X + 1
  have hs : s ≠ 0 := by
    have h : s.natDegree = 1 := by unfold s; compute_degree!
    rintro he
    simp [he] at h
  have hq : q ≠ 0 := RatFunc.denom_ne_zero z
  have hz : toRat p / toRat q = z := RatFunc.num_div_denom z
  have hu : toRat s = U + 1 := by simp [s, RatFunc.algebraMap_X]
  intro h
  rw [← hz, ← hu] at h
  have he := rational_poly_eq hq hs h
  have ev (v : P) : v.eval 1 = 0 → s ∣ v := by
    intro hv
    simpa [s, CharTwo.sub_eq_add] using (Polynomial.dvd_iff_isRoot.mpr hv)
  have hq₀ : q.eval 1 = 0 := by
    have ha := congrArg (Polynomial.eval 1) he
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, s,
      Polynomial.eval_X, Polynomial.eval_one, CharTwo.add_self_eq_zero, mul_zero] at ha
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp ha.symm).resolve_left hr)
  obtain ⟨d, hd⟩ := ev q hq₀
  have he' : (p ^ 2 + p * q) * s = (r * s * d ^ 2) * s := by rw [he, hd]; ring
  have hp₀ : p.eval 1 = 0 := by
    have ha := congrArg (Polynomial.eval 1) (mul_right_cancel₀ hs he')
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, s,
      Polynomial.eval_X, Polynomial.eval_one, CharTwo.add_self_eq_zero, mul_zero, zero_mul,
      hq₀, add_zero] at ha
    exact eq_zero_of_pow_eq_zero ha
  obtain ⟨a, b, hab⟩ := RatFunc.isCoprime_num_denom z
  have ha := congrArg (Polynomial.eval 1) hab
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
    show z.num.eval 1 = 0 from hp₀, show z.denom.eval 1 = 0 from hq₀, mul_zero, add_zero] at ha
  exact zero_ne_one ha

private theorem noAS_U (z : K) : z ^ 2 + z ≠ U := by
  intro h
  let p := z.num
  let q := z.denom
  have hq : q ≠ 0 := RatFunc.denom_ne_zero z
  have hz : toRat p / toRat q = z := RatFunc.num_div_denom z
  have h' : (toRat p / toRat q) ^ 2 + toRat p / toRat q = toRat Polynomial.X / toRat 1 := by
    simp only [hz, map_one, div_one]
    exact h
  have he : p ^ 2 + p * q = Polynomial.X * q ^ 2 := by
    simpa only [mul_one] using rational_poly_eq hq one_ne_zero h'
  have hp : p ≠ 0 := by
    rintro hp
    simp [hp, Polynomial.X_ne_zero, hq] at he
  have hd := congrArg Polynomial.natDegree he
  rw [Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero _ hq),
    Polynomial.natDegree_X, Polynomial.natDegree_pow] at hd
  by_cases hle : p.natDegree ≤ q.natDegree
  · have hh := Polynomial.natDegree_add_le (p ^ 2) (p * q)
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_mul hp hq, hd] at hh
    omega
  · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt, Polynomial.natDegree_pow] at hd
    · omega
    · rw [Polynomial.natDegree_pow, Polynomial.natDegree_mul hp hq]
      omega

private theorem noAS_T (z : K) : z ^ 2 + z ≠ U / (U + 1) :=
  noAS_pole (r := Polynomial.X) (by simp) z

private theorem noAS_UT (z : K) : z ^ 2 + z ≠ U + U / (U + 1) := by
  have hne : U + 1 ≠ 0 := by
    have hm : toRat (Polynomial.X + 1) = U + 1 := by
      rw [map_add, map_one, RatFunc.algebraMap_X]
    rw [← hm, map_ne_zero_iff _ toRat_injective]
    have he : (Polynomial.X + 1 : P).natDegree = 1 := by compute_degree!
    rintro h
    simp [h] at he
  have he : U + U / (U + 1) = U ^ 2 / (U + 1) := by
    field_simp [hne]
    grind only [CharTwo.two_eq_zero (R := K)]
  rw [he]
  have hm : toRat (Polynomial.X ^ 2) = U ^ 2 := by rw [map_pow, RatFunc.algebraMap_X]
  rw [← hm]
  exact noAS_pole (r := Polynomial.X ^ 2) (by simp) z

private theorem monic_quadratic_form {R : Type*} [Field R] {p : Polynomial R}
    (hm : p.Monic) (hd : p.natDegree = 2) :
    p = Polynomial.X ^ 2 + Polynomial.C (p.coeff 1) * Polynomial.X +
      Polynomial.C (p.coeff 0) := by
  have hp : p.coeff 2 = 1 := by simpa only [hd] using hm.coeff_natDegree
  ext n
  by_cases hn : n < 3
  · interval_cases n <;> simp [Polynomial.coeff_X_pow, hp]
  · have hz := Polynomial.coeff_eq_zero_of_natDegree_lt (p := p) (n := n) (by omega)
    simp [hz, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C,
      show n ≠ 2 by omega, show 1 ≠ n by omega, show n ≠ 0 by omega]

private theorem artinSchreier_div {R : Type*} [Field R] {a b c : R} (hb : b ≠ 0)
    (he : a ^ 2 + a * b = c * b ^ 2) : (a / b) ^ 2 + a / b = c := by
  have h : a / b = a * b / b ^ 2 := by rw [pow_two, mul_div_mul_right _ _ hb]
  calc
    _ = a ^ 2 / b ^ 2 + a * b / b ^ 2 := congrArg₂ (· + ·) (div_pow ..) h
    _ = c := by rw [← add_div, he, mul_div_cancel_right₀ _ (pow_ne_zero _ hb)]

private theorem quartic_no_root {R : Type*} [Field R] [CharP R 2] (u t g l z : R)
    (hg : g ^ 2 + g ≠ 0) (ht : ∀ w, w ^ 2 + w ≠ t) :
    additiveQuartic (g ^ 2 + g) z + quarticConstant u t g l ≠ 0 := by
  intro h
  let v := (z + l) ^ 2 + (z + l) + u + g ^ 2 * t
  have he : v ^ 2 + (g ^ 2 + g) * v + (g ^ 2 + g) ^ 2 * t = 0 := by
    unfold additiveQuartic quarticConstant at h
    dsimp [v]
    grind only [CharTwo.two_eq_zero (R := R)]
  apply ht (v / (g ^ 2 + g))
  apply artinSchreier_div hg
  grind only [CharTwo.two_eq_zero (R := R)]

-- A quadratic factor forces one of the three nonzero Artin–Schreier classes to vanish.
private theorem quadratic_factor_impossible {R : Type*} [Field R] [CharP R 2]
    (u t g l a b d : R) (hg : g ^ 2 + g ≠ 0)
    (ht : ∀ w, w ^ 2 + w ≠ t) (hu : ∀ w, w ^ 2 + w ≠ u)
    (hut : ∀ w, w ^ 2 + w ≠ u + t)
    (h₂ : b + d + a ^ 2 = 1 + (g ^ 2 + g))
    (h₁ : a * (b + d) = g ^ 2 + g)
    (h₀ : b * d = quarticConstant u t g l) : False := by
  let q := g ^ 2 + g
  let k := u + g ^ 2 * t
  let b' := b + l ^ 2 + a * l
  let d' := d + l ^ 2 + a * l
  have hprod : b' * d' = k ^ 2 + q * k + q ^ 2 * t := by
    unfold quarticConstant at h₀
    dsimp [b', d', k, q]
    grind only [CharTwo.two_eq_zero (R := R)]
  have hsum : b' + d' = 1 + q + a ^ 2 := by
    dsimp [b', d', q]
    grind only [CharTwo.two_eq_zero (R := R)]
  have hA : (a + 1) * (a + g) * (a + g + 1) = 0 := by
    grind only [CharTwo.two_eq_zero (R := R)]
  have hclass : a = 1 ∨ a = g ∨ a = g + 1 := by
    rcases mul_eq_zero.mp hA with ha | ha
    · rcases mul_eq_zero.mp ha with ha | ha
      · left; grind only [CharTwo.two_eq_zero (R := R)]
      · right; left; grind only [CharTwo.two_eq_zero (R := R)]
    · right; right; grind only [CharTwo.two_eq_zero (R := R)]
  have hg₀ : g ≠ 0 := by rintro rfl; simp at hg
  have hg₁ : g + 1 ≠ 0 := by
    intro h
    apply hg
    linear_combination g * h
  have solve (s r : R) (hs : s ≠ 0)
      (hbd : b' + d' = s) (hq : q + s = s ^ 2)
      (hk : r * s ^ 2 = s ^ 2 * k + q ^ 2 * t) :
      ((b' + k) / s) ^ 2 + (b' + k) / s = r := by
    field_simp [hs]
    grind only [CharTwo.two_eq_zero (R := R)]
  rcases hclass with h | h | h
  · apply ht ((b' + k) / q)
    have he : b' + d' = q := by rw [h] at hsum; grind only [CharTwo.two_eq_zero (R := R)]
    field_simp [show q ≠ 0 from hg]
    grind only [CharTwo.two_eq_zero (R := R)]
  · apply hu ((b' + k) / (g + 1))
    refine solve (g + 1) u hg₁ ?_ ?_ ?_
    · rw [h] at hsum
      dsimp [q] at hsum
      grind only [CharTwo.two_eq_zero (R := R)]
    · change g ^ 2 + g + (g + 1) = (g + 1) ^ 2
      grind only [CharTwo.two_eq_zero (R := R)]
    · dsimp [q, k]
      grind only [CharTwo.two_eq_zero (R := R)]
  · apply hut ((b' + k) / g)
    refine solve g (u + t) hg₀ ?_ ?_ ?_
    · rw [h] at hsum
      dsimp [q] at hsum
      grind only [CharTwo.two_eq_zero (R := R)]
    · change g ^ 2 + g + g = g ^ 2
      grind only [CharTwo.two_eq_zero (R := R)]
    · dsimp [q, k]
      grind only [CharTwo.two_eq_zero (R := R)]

private theorem relative_quartic_irreducible {R : Type*} [Field R] [CharP R 2]
    (u t g l : R) (hg : g ^ 2 + g ≠ 0)
    (ht : ∀ z, z ^ 2 + z ≠ t) (hu : ∀ z, z ^ 2 + z ≠ u)
    (hut : ∀ z, z ^ 2 + z ≠ u + t) :
    Irreducible (additiveQuartic (Polynomial.C (g ^ 2 + g)) Polynomial.X +
      Polynomial.C (quarticConstant u t g l)) := by
  let f := additiveQuartic (Polynomial.C (g ^ 2 + g)) Polynomial.X +
      Polynomial.C (quarticConstant u t g l)
  rw [(relative_quartic_monic _ _).irreducible_iff_natDegree']
  constructor
  · intro h
    have hd := congrArg Polynomial.natDegree h
    rw [relative_quartic_degree, Polynomial.natDegree_one] at hd
    omega
  · intro a b ha hb he hbdeg
    change a * b = f at he
    have hdeg : f.natDegree = 4 := relative_quartic_degree _ _
    rw [Finset.mem_Ioc, relative_quartic_degree] at hbdeg
    have hsum := ha.natDegree_mul hb
    rw [he, hdeg] at hsum
    obtain h₁ | h₂ : b.natDegree = 1 ∨ b.natDegree = 2 := by omega
    · have hval := congrArg (Polynomial.eval (-b.coeff 0)) he
      change (a * b).eval (-b.coeff 0) = f.eval (-b.coeff 0) at hval
      rw [Polynomial.eval_mul, hb.eq_X_add_C h₁] at hval
      exact quartic_no_root u t g l (b.coeff 0) hg ht (by
        simpa [f, additiveQuartic, CharTwo.neg_eq, CharTwo.add_self_eq_zero] using hval.symm)
    · have ha₂ : a.natDegree = 2 := by omega
      rw [monic_quadratic_form ha ha₂, monic_quadratic_form hb h₂] at he
      have hc (n : ℕ) := congrArg (fun p : Polynomial R => p.coeff n) he
      have e₀ := hc 0
      have e₁ := hc 1
      have e₂ := hc 2
      have e₃ := hc 3
      simp only [f, additiveQuartic, Polynomial.coeff_add, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_one, Polynomial.coeff_mul, Polynomial.coeff_C,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e₀ e₁ e₂ e₃
      norm_num [Finset.sum_range_succ] at e₀ e₁ e₂ e₃
      have h : b.coeff 1 = a.coeff 1 := by
        grind only [CharTwo.two_eq_zero (R := R)]
      rw [h] at e₁ e₂
      apply quadratic_factor_impossible u t g l (a.coeff 1) (a.coeff 0) (b.coeff 0) hg ht hu hut
        _ _ e₀
      · simpa only [pow_two, add_comm, add_left_comm, add_assoc] using e₂
      · simpa only [mul_add, mul_comm, add_comm] using e₁

private theorem comp_injective (q : P) (hq : 0 < q.natDegree) :
    Function.Injective (Polynomial.compRingHom q) := by
  apply (RingHom.injective_iff_ker_eq_bot _).mpr
  apply le_antisymm _ bot_le
  intro p hp
  change p = 0
  change p.comp q = 0 at hp
  have hd := congrArg Polynomial.natDegree hp
  rw [Polynomial.natDegree_comp, Polynomial.natDegree_zero] at hd
  have h : p.natDegree = 0 := (Nat.mul_eq_zero.mp hd).resolve_right hq.ne'
  have he := congrArg (fun f : P => f.comp q) (Polynomial.eq_C_of_natDegree_eq_zero h)
  change p.comp q = (Polynomial.C (p.coeff 0)).comp q at he
  rwa [Polynomial.C_comp, ← Polynomial.eq_C_of_natDegree_eq_zero h, hp, eq_comm] at he

private noncomputable def baseToU : P →+* K :=
  toRat.comp (Polynomial.compRingHom (Polynomial.X ^ 2 + Polynomial.X))

private theorem baseToU_injective : Function.Injective baseToU := by
  have hd : (Polynomial.X ^ 2 + Polynomial.X : P).natDegree = 2 := by compute_degree!
  exact toRat_injective.comp (comp_injective _ (by rw [hd]; decide))

private noncomputable def shiftU : P →+* K :=
  toRat.comp (Polynomial.compRingHom (Polynomial.X + 1))

private theorem shiftU_injective : Function.Injective shiftU := by
  have hd : (Polynomial.X + 1 : P).natDegree = 1 := by compute_degree!
  exact toRat_injective.comp (comp_injective _ (by rw [hd]; decide))

private noncomputable def conjugate : K →+* K :=
  IsFractionRing.lift shiftU_injective

private theorem baseToU_X : baseToU Polynomial.X = U ^ 2 + U := by
  change toRat (Polynomial.X.comp (Polynomial.X ^ 2 + Polynomial.X)) = _
  rw [Polynomial.X_comp, map_add, map_pow, RatFunc.algebraMap_X]

private theorem conjugate_map (p : P) : conjugate (toRat p) = shiftU p :=
  IsFractionRing.lift_algebraMap shiftU_injective p

private theorem conjugate_U : conjugate U = U + 1 := by
  have h : toRat Polynomial.X = U := RatFunc.algebraMap_X
  rw [← h, conjugate_map]
  change toRat (Polynomial.X.comp (Polynomial.X + 1)) = _
  rw [Polynomial.X_comp, map_add, map_one, h]

private theorem conjugate_fixes : conjugate.comp baseToU = baseToU := by
  apply Polynomial.ringHom_ext
  · intro a
    change conjugate (toRat ((Polynomial.C a).comp _)) = toRat ((Polynomial.C a).comp _)
    simp only [Polynomial.C_comp, conjugate_map]
    change toRat ((Polynomial.C a).comp _) = _
    rw [Polynomial.C_comp]
  · simp only [RingHom.comp_apply, baseToU_X, map_pow, map_add, conjugate_U]
    grind only [CharTwo.two_eq_zero (R := K)]

private theorem norm_irreducible (p : PP) (f : Polynomial K) (hp : p.IsPrimitive)
    (hf : f.Monic) (hi : Irreducible f) (hdeg : p.natDegree = 2 * f.natDegree)
    (hpos : 0 < p.natDegree) (hconj : f.map conjugate ≠ f) (hdvd : f ∣ p.map baseToU) :
    Irreducible p := by
  refine ⟨Polynomial.not_isUnit_of_natDegree_pos _ hpos, ?_⟩
  intro a b he
  have hp₀ : p ≠ 0 := by rintro rfl; simp at hpos
  have ha : a ≠ 0 := by rintro rfl; simp [hp₀] at he
  have hb : b ≠ 0 := by rintro rfl; simp [hp₀] at he
  have hsum := Polynomial.natDegree_mul ha hb
  rw [← he] at hsum
  have hprim (g : PP) (hzero : g.natDegree = 0) (hd : g ∣ p) : IsUnit g := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hzero] at hd ⊢
    exact (hp _ hd).map Polynomial.C
  have hbig (g : PP) (hg : g ≠ 0) (hd : f ∣ g.map baseToU) : p.natDegree ≤ g.natDegree := by
    have hc : IsCoprime f (f.map conjugate) :=
      hi.coprime_iff_not_dvd.mpr (fun h => hconj
        (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hf (hf.map _) h
          (by rw [Polynomial.natDegree_map])))
    have h' : f.map conjugate ∣ g.map baseToU := by
      have h := map_dvd (Polynomial.mapRingHom conjugate) hd
      simpa only [Polynomial.coe_mapRingHom, Polynomial.map_map, conjugate_fixes] using h
    have h := Polynomial.natDegree_le_of_dvd (hc.mul_dvd hd h')
      ((Polynomial.map_eq_zero_iff baseToU_injective).not.mpr hg)
    rw [Polynomial.natDegree_mul hf.ne_zero (hf.map _).ne_zero, Polynomial.natDegree_map,
      Polynomial.natDegree_map_eq_of_injective baseToU_injective, ← two_mul, ← hdeg] at h
    exact h
  rw [he, Polynomial.map_mul] at hdvd
  rcases hi.prime.dvd_mul.mp hdvd with h | h
  · have hh := hbig a ha h
    exact Or.inr (hprim b (by omega) ⟨a, by rw [he, mul_comm]⟩)
  · have hh := hbig b hb h
    exact Or.inl (hprim a (by omega) ⟨b, he⟩)

private noncomputable def xK : K := U ^ 2 + U

private theorem xK_ne_zero : xK ≠ 0 := by
  change U ^ 2 + U ≠ 0
  rw [← baseToU_X]
  exact (map_ne_zero_iff _ baseToU_injective).mpr Polynomial.X_ne_zero

private theorem u_add_one_ne_zero : U + 1 ≠ 0 := by
  intro h
  apply xK_ne_zero
  rw [show xK = U * (U + 1) by unfold xK; ring, h, mul_zero]

private noncomputable abbrev tK : K := U / (U + 1)

private theorem xK_mul_tK : xK * tK = xK + U := by
  unfold xK tK
  field_simp [u_add_one_ne_zero]
  grind only [CharTwo.two_eq_zero (R := K)]

private noncomputable abbrev fullLinear : Polynomial K :=
  additiveQuartic (Polynomial.C (cFull xK ^ 2 + cFull xK + xK)) Polynomial.X

private noncomputable def fullRelative : Polynomial K :=
  fullLinear + Polynomial.C ((fullConstRe xK + fullConstIm xK * U) / xK ^ 16)

private theorem fullRelative_monic : fullRelative.Monic := relative_quartic_monic _ _

private theorem fullRelative_natDegree : fullRelative.natDegree = 4 := relative_quartic_degree _ _

private theorem map_xK : conjugate xK = xK := by
  change conjugate (U ^ 2 + U) = U ^ 2 + U
  rw [← baseToU_X]
  exact DFunLike.congr_fun conjugate_fixes Polynomial.X

private theorem fullIm_ne_zero : fullConstIm xK ≠ 0 := by
  have h₀ : fullConstIm (Polynomial.X : P) ≠ 0 := by
    intro h
    have he := congrArg (Polynomial.eval 0) h
    simp [fullConstIm] at he
  have he : baseToU (fullConstIm Polynomial.X) = fullConstIm xK := by
    have hx : baseToU Polynomial.X = xK := baseToU_X
    simp only [fullConstIm, map_add, map_pow, map_one, hx]
  rw [← he]
  exact (map_ne_zero_iff _ baseToU_injective).mpr h₀

private theorem fullRelative_irreducible : Irreducible fullRelative := by
  have hq : cFull xK ^ 2 + cFull xK + xK ≠ 0 := by
    have h₀ : cFull (Polynomial.X : P) ^ 2 + cFull Polynomial.X + Polynomial.X ≠ 0 := by
      intro h
      have he := congrArg (Polynomial.eval 1) h
      norm_num [cFull, CharTwo.add_self_eq_zero] at he
    have he : baseToU (cFull Polynomial.X ^ 2 + cFull Polynomial.X + Polynomial.X) =
        cFull xK ^ 2 + cFull xK + xK := by
      have hx : baseToU Polynomial.X = xK := baseToU_X
      simp only [cFull, map_add, map_pow, hx]
    rw [← he]
    exact (map_ne_zero_iff _ baseToU_injective).mpr h₀
  have hq' : (cFull xK + U) ^ 2 + (cFull xK + U) = cFull xK ^ 2 + cFull xK + xK :=
    q_eq (cFull xK) (rfl : U ^ 2 + U = xK)
  let g := cFull xK + U
  let l := fullShift xK U / xK ^ 4
  have hl : xK ^ 4 * l = fullShift xK U := mul_div_cancel₀ _ (pow_ne_zero _ xK_ne_zero)
  have hconst := scaledConst_scale xK U tK g l (k := 4) (by decide) xK_mul_tK
  rw [hl, fullConst_eq xK U rfl] at hconst
  have hcn : (fullConstRe xK + fullConstIm xK * U) / xK ^ 16 =
      quarticConstant U tK g l := by
    rw [hconst]
    exact mul_div_cancel_left₀ _ (pow_ne_zero _ xK_ne_zero)
  unfold fullRelative
  rw [hcn]
  change Irreducible (additiveQuartic (Polynomial.C _) Polynomial.X + _)
  rw [← hq']
  exact relative_quartic_irreducible U tK g l (hq' ▸ hq) noAS_T noAS_U noAS_UT

private theorem conjugate_fullRelative :
    fullRelative.map conjugate = fullLinear +
      Polynomial.C ((fullConstRe xK + fullConstIm xK * (U + 1)) / xK ^ 16) := by
  simp only [fullRelative, fullLinear, additiveQuartic, cFull, fullConstRe, fullConstIm,
    Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one,
    Polynomial.map_C, Polynomial.map_X, map_div₀, map_add, map_mul, map_pow, map_one,
    map_xK, conjugate_U]

private theorem fullRelative_distinct : fullRelative.map conjugate ≠ fullRelative := by
  intro he
  rw [conjugate_fullRelative, fullRelative] at he
  have he' := Polynomial.C_injective (add_left_cancel he)
  have he₁ := (div_left_inj' (pow_ne_zero 16 xK_ne_zero)).mp he'
  apply fullIm_ne_zero
  linear_combination he₁

private theorem fullRelative_dvd : fullRelative ∣ openHighOcticPoly.map baseToU := by
  let x : Polynomial K := Polynomial.C xK
  let r := Polynomial.C (fullConstRe xK)
  let s := Polynomial.C (fullConstIm xK)
  let u : Polynomial K := Polynomial.C U
  let l := fullLinear
  let n := Polynomial.C (fullConstNorm xK)
  have hx : x ≠ 0 := Polynomial.C_ne_zero.mpr xK_ne_zero
  have hnorm : r ^ 2 + r * s + x * s ^ 2 = x ^ 16 * n := by
    simpa only [r, s, x, n, map_add, map_mul, map_pow] using
      congrArg (Polynomial.C (R := K)) (fullConst_norm xK)
  have hp : openHighOcticPoly.map baseToU = x ^ 16 * l ^ 2 + s * l + n := by
    have hx' : baseToU Polynomial.X = xK := baseToU_X
    simp only [openHighOcticPoly, x, l, s, n, additiveQuartic, cFull,
      fullConstIm, fullConstNorm, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X, Polynomial.map_one, hx', map_add, map_pow, map_one]
  have h₁ : x ^ 16 * fullRelative = x ^ 16 * l + r + s * u := by
    unfold fullRelative
    have he : xK ^ 16 * ((fullConstRe xK + fullConstIm xK * U) / xK ^ 16) =
        fullConstRe xK + fullConstIm xK * U := mul_div_cancel₀ _ (pow_ne_zero _ xK_ne_zero)
    have hc := congrArg (Polynomial.C (R := K)) he
    simp only [map_add, map_mul, map_pow] at hc
    simpa only [l, x, r, s, u, mul_add, add_assoc] using congrArg
      (fun z : Polynomial K => Polynomial.C xK ^ 16 * fullLinear + z) hc
  have h₂ : x ^ 16 * fullRelative.map conjugate = x ^ 16 * l + r + s * (u + 1) := by
    rw [conjugate_fullRelative]
    have he : xK ^ 16 * ((fullConstRe xK + fullConstIm xK * (U + 1)) / xK ^ 16) =
        fullConstRe xK + fullConstIm xK * (U + 1) := mul_div_cancel₀ _ (pow_ne_zero _ xK_ne_zero)
    have hc := congrArg (Polynomial.C (R := K)) he
    simp only [map_add, map_mul, map_pow, map_one] at hc
    simpa only [l, x, r, s, u, mul_add, add_assoc] using congrArg
      (fun z : Polynomial K => Polynomial.C xK ^ 16 * fullLinear + z) hc
  have hu : u ^ 2 + u = x := by simp only [u, x, ← map_add, ← map_pow, xK]
  have h := norm_identity x u (x ^ 16 * l) r s hu
  rw [← h₁, ← h₂, hnorm] at h
  have he : x ^ 16 * (fullRelative * (x ^ 16 * fullRelative.map conjugate)) =
      x ^ 16 * openHighOcticPoly.map baseToU := by
    rw [← mul_assoc, h, hp]
    ring
  exact ⟨_, (mul_left_cancel₀ (pow_ne_zero _ hx) he).symm⟩

theorem openHighOcticPoly_irreducible : Irreducible openHighOcticPoly := by
  apply norm_irreducible _ fullRelative high_primitive fullRelative_monic fullRelative_irreducible
    _ _ fullRelative_distinct fullRelative_dvd <;>
    rw [openHighOcticPoly_natDegree]
  · rw [fullRelative_natDegree]
  · decide

theorem openHighOcticPoly_irreducible_ratFunc :
    Irreducible (openHighOcticPoly.map (algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)))) :=
  high_primitive.irreducible_iff_irreducible_map_fraction_map.mp openHighOcticPoly_irreducible

theorem openOddHighQuarticPoly_natDegree : openOddHighQuarticPoly.natDegree = 4 := by
  dsimp only [openOddHighQuarticPoly]
  compute_degree!

private theorem odd_primitive : openOddHighQuarticPoly.IsPrimitive := by
  apply power_leading_primitive _ 4 1 1
  · norm_num only [openOddHighQuarticPoly, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
      Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, pow_one,
      ite_true, ite_false, add_zero, Polynomial.eval_zero, zero_pow (by decide : 4 ≠ 0), zero_add]
  · norm_num only [openOddHighQuarticPoly, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
      Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, pow_one,
      ite_true, ite_false, add_zero, Polynomial.eval_zero, zero_pow (by decide : 4 ≠ 0), zero_add]

private def oddShift {R : Type*} [CommRing R] (x u : R) : R := x + x ^ 2 + (1 + x) * u

private noncomputable def oddRelativeField : Polynomial K :=
  let l := oddShift xK U
  let c := cOdd xK
  Polynomial.X ^ 2 + Polynomial.C c * Polynomial.X +
    Polynomial.C (l ^ 2 + c * l + c ^ 2 * tK)

private theorem quadratic_monic {R : Type*} [Field R] (c d : R) :
    (Polynomial.X ^ 2 + Polynomial.C c * Polynomial.X + Polynomial.C d).Monic := by
  monicity!

private theorem quadratic_degree {R : Type*} [Field R] (c d : R) :
    (Polynomial.X ^ 2 + Polynomial.C c * Polynomial.X + Polynomial.C d).natDegree = 2 := by
  compute_degree!

private theorem oddRelativeField_monic : oddRelativeField.Monic := quadratic_monic _ _

private theorem oddRelativeField_degree : oddRelativeField.natDegree = 2 := quadratic_degree _ _

private theorem oddRelativeField_irreducible : Irreducible oddRelativeField := by
  have hc : cOdd xK ≠ 0 := by
    have h₀ : cOdd (Polynomial.X : P) ≠ 0 := by
      intro h
      have he := congrArg (Polynomial.eval 0) h
      simp [cOdd] at he
    have he : baseToU (cOdd Polynomial.X) = cOdd xK := by
      have hx : baseToU Polynomial.X = xK := baseToU_X
      simp only [cOdd, map_add, map_pow, map_one, hx]
    rw [← he]
    exact (map_ne_zero_iff _ baseToU_injective).mpr h₀
  have he (z : K) : oddRelativeField.eval z ≠ 0 := by
    intro h
    have hh : z ^ 2 + cOdd xK * z + (oddShift xK U ^ 2 + cOdd xK * oddShift xK U +
          cOdd xK ^ 2 * tK) = 0 := by
      simpa only [oddRelativeField, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C] using h
    apply noAS_T ((z + oddShift xK U) / cOdd xK)
    apply artinSchreier_div hc
    grind only [CharTwo.two_eq_zero (R := K)]
  rw [oddRelativeField_monic.irreducible_iff_natDegree']
  constructor
  · intro h
    have hd := congrArg Polynomial.natDegree h
    rw [oddRelativeField_degree, Polynomial.natDegree_one] at hd
    omega
  · intro a b _ hb h hbdeg
    rw [Finset.mem_Ioc, oddRelativeField_degree] at hbdeg
    have h₁ : b.natDegree = 1 := by omega
    have hv := congrArg (Polynomial.eval (-b.coeff 0)) h
    change (a * b).eval (-b.coeff 0) = oddRelativeField.eval (-b.coeff 0) at hv
    rw [Polynomial.eval_mul, hb.eq_X_add_C h₁] at hv
    exact he _ (by simpa using hv.symm)

private theorem conjugate_oddRelativeField :
    oddRelativeField.map conjugate =
      Polynomial.X ^ 2 + Polynomial.C (cOdd xK) * Polynomial.X +
        Polynomial.C (oddShift xK (U + 1) ^ 2 + cOdd xK * oddShift xK (U + 1) +
          cOdd xK ^ 2 * conjugate tK) := by
  simp only [oddRelativeField, oddShift, cOdd, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_one, map_add, map_pow,
    map_mul,
    map_one, map_xK, conjugate_U]

private theorem xK_mul_conj_tK : xK * conjugate tK = xK + (U + 1) := by
  simpa only [map_mul, map_add, map_xK, conjugate_U] using congrArg conjugate xK_mul_tK

private theorem oddRelativeField_distinct :
    oddRelativeField.map conjugate ≠ oddRelativeField := by
  intro h
  rw [conjugate_oddRelativeField, oddRelativeField] at h
  have h₀ := Polynomial.C_injective (add_left_cancel h)
  have hc : xK * ((1 + xK) ^ 2 + cOdd xK * (1 + xK)) + cOdd xK ^ 2 ≠ 0 := by
    have h₀ : Polynomial.X * ((1 + Polynomial.X) ^ 2 +
        cOdd Polynomial.X * (1 + Polynomial.X)) + cOdd Polynomial.X ^ 2 ≠ (0 : P) := by
      intro he
      have := congrArg (Polynomial.eval 0) he
      simp [cOdd] at this
    have hx : baseToU Polynomial.X = xK := baseToU_X
    simpa only [cOdd, map_add, map_pow, map_mul, map_one, hx] using
      (map_ne_zero_iff _ baseToU_injective).mpr h₀
  apply hc
  have h₁ := congrArg (xK * ·) h₀
  clear h h₀ hc
  unfold oddShift at h₁
  have h₂ := xK_mul_tK
  have h₃ := xK_mul_conj_tK
  grind only [CharTwo.two_eq_zero (R := K)]

private theorem oddRelativeField_dvd : oddRelativeField ∣ openOddHighQuarticPoly.map baseToU := by
  let x : Polynomial K := Polynomial.C xK
  let u : Polynomial K := Polynomial.C U
  let z : Polynomial K := Polynomial.X
  have hu : u ^ 2 + u = x := by simp only [u, x, xK, map_add, map_pow]
  have h₁ : oddRelative x u z = x * oddRelativeField := by
    have ht := congrArg (Polynomial.C (R := K)) xK_mul_tK
    simp only [map_add, map_mul] at ht
    unfold oddRelative oddRelativeField oddShift cOdd
    dsimp only [x, u, z]
    simp only [map_add, map_mul, map_pow, map_one]
    linear_combination (norm := grind only [CharTwo.two_eq_zero (R := Polynomial K)])
      (1 + Polynomial.C xK ^ 2) ^ 2 * (-ht)
  have h₂ : oddRelative x (u + 1) z = x * oddRelativeField.map conjugate := by
    have ht := congrArg (Polynomial.C (R := K)) xK_mul_conj_tK
    simp only [map_add, map_mul, map_one] at ht
    rw [conjugate_oddRelativeField]
    unfold oddRelative oddShift cOdd
    dsimp only [x, u, z]
    simp only [map_add, map_mul, map_pow, map_one]
    linear_combination (norm := grind only [CharTwo.two_eq_zero (R := Polynomial K)])
      (1 + Polynomial.C xK ^ 2) ^ 2 * (-ht)
  have hp : openOddHighQuarticPoly.map baseToU =
      x * z ^ 4 + (x ^ 5 + x ^ 2 + x + 1) * z ^ 2 + (x ^ 4 + 1) * z +
        (x ^ 9 + x ^ 6 + x ^ 2 + x) := by
    have hx : baseToU Polynomial.X = xK := baseToU_X
    simp only [openOddHighQuarticPoly, x, z, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, Polynomial.map_one, hx,
      map_pow, map_add, map_one]
  have h := oddNorm x u z hu
  rw [h₁, h₂, ← hp] at h
  have he : x * (oddRelativeField * (x * oddRelativeField.map conjugate)) =
      x * openOddHighQuarticPoly.map baseToU := by rwa [← mul_assoc]
  exact ⟨_, (mul_left_cancel₀ (Polynomial.C_ne_zero.mpr xK_ne_zero : x ≠ 0) he).symm⟩

theorem openOddHighQuarticPoly_irreducible : Irreducible openOddHighQuarticPoly := by
  apply norm_irreducible _ oddRelativeField odd_primitive oddRelativeField_monic
    oddRelativeField_irreducible _ _ oddRelativeField_distinct oddRelativeField_dvd <;>
    rw [openOddHighQuarticPoly_natDegree]
  · rw [oddRelativeField_degree]
  · decide

theorem openOddHighQuarticPoly_irreducible_ratFunc :
    Irreducible (openOddHighQuarticPoly.map
      (algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)))) :=
  odd_primitive.irreducible_iff_irreducible_map_fraction_map.mp openOddHighQuarticPoly_irreducible

end Irreducibility

end ModuloFourMeanders
