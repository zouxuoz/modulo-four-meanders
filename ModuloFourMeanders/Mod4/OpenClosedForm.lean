import ModuloFourMeanders.Mod4.OpenWeight
import ModuloFourMeanders.Mod4.UnorderedClosed

/-! # The residue evaluator for open meanders -/

namespace ModuloFourMeanders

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


private theorem pow_false_one_mod_four {t : ℕ} (ht : 5 ≤ t) (ho : t % 4 = 1) :
    isPowTwo (t + 1) = false := by
  rw [show t + 1 = 2 * (2 * (t / 4) + 1) by omega, power_even, power_odd]
  simp [show t / 4 ≠ 0 by omega]

private theorem four_formula (h : ℕ) (hh : 1 ≤ h) :
    2 * (isPowTwo h).toNat + ((h + 1) * closedMeanderCount h) / 2 +
      2 * (decide (3 ≤ oddPart h) && isPowTwo (oddPart h + 1)).toNat ≡
      openMod4Formula (4 * h) [MOD 4] := by
  by_cases one : h = 1
  · subst h; rw [closedMeanderCount_one]; decide +kernel
  by_cases two : h = 2
  · subst h; rw [show closedMeanderCount 2 = 2 by decide +kernel]; decide +kernel
  have half := half_succ_mul_closedMeanderCount_mod_four h hh
  have ti := oddPart_odd (by omega : h ≠ 0)
  simp only [openMod4Formula, show 4 * h ≠ 0 by omega, show 4 * h % 2 ≠ 1 by omega,
    show 4 * h / 2 % 2 ≠ 1 by omega, show 4 * h / 4 = h by omega, ↓reduceIte]
  simp only [one, ↓reduceIte, Nat.ModEq] at half
  rw [Nat.ModEq, ← oddPart_eq_one]
  by_cases odd : h % 2 = 1
  · have strip := oddPart_odd_input h odd
    simp only [odd, ↓reduceIte] at half
    simp only [strip, one, false_and, decide_false, Bool.false_bne, true_and,
      show 3 ≤ h by omega, decide_true, Bool.true_and, Bool.toNat_false, Nat.mul_zero,
      Nat.zero_add]
    by_cases sec : h % 4 = 1
    · have ev := closedMod4Formula_one_mod_four h (by omega) sec
      rw [show (h - 1) / 4 = h / 4 by omega] at ev
      rw [ev, show (h + 1) / 2 = 2 * (h / 4) + 1 by omega] at half
      simp only [sec, decide_true, Bool.true_and, pow_false_one_mod_four (by omega) sec,
        Bool.bne_false, Bool.toNat_false, Nat.mul_zero, Nat.add_zero]
      cases hb : mersenneOddPart (h / 4) <;> simp [hb] at half ⊢ <;> omega
    · have parity := closedMeanderCount_even h (by omega)
      have cls := closedMeanderCount_mod_four h
      unfold Nat.ModEq at cls
      have ev : closedMod4Formula h = 2 * (closedMod4Formula h / 2) := by omega
      rw [show (h + 1) / 2 = 2 * ((h + 1) / 4) by omega, ev] at half
      have prod (a b : ℕ) : 2 * a * (2 * b) = a * b * 4 := by ring
      simp only [prod, Nat.mul_mod_left] at half
      simp [sec]
      omega
  · have diff : oddPart h ≠ h := fun e ↦ odd (e ▸ ti)
    simp only [odd, ↓reduceIte] at half
    simp only [two, ne_eq, not_false_eq_true, and_true, diff, false_and, decide_false,
      Bool.false_and, Bool.bne_false]
    by_cases t1 : oddPart h = 1
    · have pow := (isPowTwo_iff h).mp (by rw [← oddPart_eq_one]; simp [t1])
      obtain ⟨a, ha⟩ := pow
      have mod4 : h % 4 = 0 := by
        cases a with
        | zero => simp_all
        | succ a =>
          cases a with
          | zero => simp_all
          | succ a => rw [pow_succ, pow_succ] at ha; omega
      simp [t1] at half ⊢
      omega
    · simp only [t1, ↓reduceIte, Bool.toNat_false, Nat.mul_zero, Nat.zero_add,
        decide_false, Bool.false_bne] at half ⊢
      have ge : 3 ≤ oddPart h := by omega
      simp only [ge, decide_true, Bool.true_and]
      by_cases sec : oddPart h % 4 = 1
      · have gt : 5 ≤ oddPart h := by omega
        simp only [sec, ↓reduceIte, decide_true, Bool.true_and, pow_false_one_mod_four gt sec,
          Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at half ⊢
        exact half
      · simp [sec] at half ⊢
        cases b : isPowTwo (oddPart h + 1) <;> simp [b] at half ⊢ <;> omega

/-- The fourth crossing class reduces exactly to the exterior-weight congruence. -/
private theorem openMeanderCount_four_mul_mod_four_iff_weight (h : ℕ) (hh : 1 ≤ h) :
    openMeanderCount (4 * h) ≡ openMod4Formula (4 * h) [MOD 4] ↔
    openExteriorWeight h ≡ openMeanderCount (2 * h) +
      2 * (decide (3 ≤ oddPart h) && isPowTwo (oddPart h + 1)).toNat [MOD 4] := by
  have red := openMeanderCount_four_mul_mod_four_reduction h hh
  have form := four_formula h hh
  have cls := closedMeanderCount_even_mod_four h hh
  have p := openMeanderCount_mod_two h
  have q := openMeanderCount_mod_two (2 * h)
  rw [power_even] at q cls
  unfold Nat.ModEq at *
  cases b : isPowTwo h <;> simp only [b, Bool.toNat_false, Bool.toNat_true,
    Bool.false_eq_true, ↓reduceIte] at * <;> omega

/-- The odd and twice-odd crossing classes follow from the open-to-closed reductions. -/
private theorem openMeanderCount_mod_four_of_four_not_dvd (n : ℕ) (hn : ¬ 4 ∣ n) :
    openMeanderCount n ≡ openMod4Formula n [MOD 4] := by
  have nz : n ≠ 0 := by omega
  by_cases odd : n % 2 = 1
  · let m := (n + 1) / 2
    have eq := openMeanderCount_odd m (by dsimp [m]; omega)
    rw [show 2 * m - 1 = n by dsimp [m]; omega] at eq
    simpa only [eq, openMod4Formula, nz, odd, ↓reduceIte] using closedMeanderCount_mod_four m
  · let m := n / 2
    have hm : m % 2 = 1 := by dsimp [m]; omega
    have eq := openMeanderCount_two_mul_odd_mod_four m hm
    rw [show 2 * m = n by dsimp [m]; omega] at eq
    by_cases one : m = 1
    · have two : n = 2 := by dsimp [m] at one; omega
      subst n; decide +kernel
    have cls := closedMeanderCount_mod_four m
    simp only [one, ↓reduceIte] at eq
    simp only [openMod4Formula, nz, odd, ← show m = n / 2 from rfl, hm, one, ↓reduceIte]
    unfold Nat.ModEq at *
    omega


/-- Evaluation of the previously undetermined fourth crossing class. -/
theorem openMeanderCount_four_mul_mod_four (h : ℕ) (hh : 1 ≤ h) :
    openMeanderCount (4 * h) ≡ openMod4Formula (4 * h) [MOD 4] :=
  (openMeanderCount_four_mul_mod_four_iff_weight h hh).mpr (openExteriorWeight_mod_four h hh)

/-- The open-meander residue evaluator agrees with the physical count at every order. -/
theorem openMeanderCount_mod_four (n : ℕ) :
    openMeanderCount n ≡ openMod4Formula n [MOD 4] := by
  by_cases div : 4 ∣ n
  · obtain ⟨h, rfl⟩ := div
    cases h with
    | zero => decide +kernel
    | succ h => exact openMeanderCount_four_mul_mod_four _ (by omega)
  · exact openMeanderCount_mod_four_of_four_not_dvd n div

end ModuloFourMeanders
