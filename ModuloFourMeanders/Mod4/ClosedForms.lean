import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import ModuloFourMeanders.Core.Defs
import ModuloFourMeanders.Mod4.EvenClosed
import ModuloFourMeanders.Mod4.OddBridge
import ModuloFourMeanders.Mod4.EvenSemi
import ModuloFourMeanders.Mod4.TutteSurgery
import ModuloFourMeanders.Mod4.RainbowFold

/-!
# Odd Meander Shift Congruence and Complete Modulo-4 Closed Forms

Combines the symmetry bridges (`EvenClosed`, `OddBridge`, `EvenSemi`) with the
outermost-rung deletion identity (`TutteSurgery`) and Exterior-Arch Rainbow Fold
involution (`RainbowFold`) to prove:

1. **The Odd Meander Shift Congruence** (`odd_meander_shift_congruence`):
   `semiMeanderCount (2 * m + 1) ≡ closedMeanderCount (2 * m - 1) [MOD 4]` for all `m ≥ 3`.
2. **Closed meanders modulo 4** (`closedMeanderCount_mod_four`):
   `closedMeanderCount n ≡ closedMod4Formula n [MOD 4]` for all `n`.
3. **Semi-meanders modulo 4** (`semiMeanderCount_mod_four`):
   `semiMeanderCount n ≡ semiMod4Formula n [MOD 4]` for all `n`.
-/

namespace ModuloFourMeanders

/-- **Theorem A (The Odd Meander Shift Congruence).**
For every integer `m ≥ 3`, `Semi(2m + 1) ≡ Closed(2m - 1) [MOD 4]`. -/
theorem odd_meander_shift_congruence (m : ℕ) (hm : 3 ≤ m) :
    semiMeanderCount (2 * m + 1) ≡ closedMeanderCount (2 * m - 1) [MOD 4] := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  have hr : 2 ≤ r := by omega
  have h1 : semiMeanderCount (2 * (r + 1) + 1) ≡ 2 * Fintype.card (NormDisk (r + 1)) [MOD 4] :=
    semiMeanderCount_odd_mod_four_eq_two_mul_normDisk (r + 1) (by omega)
  have h2 : Fintype.card (NormDisk (r + 1)) ≡ Fintype.card (NormUnexposed r) [MOD 2] :=
    normDisk_succ_card_mod_two_eq_unexposed r hr
  have h2' : 2 * Fintype.card (NormDisk (r + 1)) ≡ 2 * Fintype.card (NormUnexposed r) [MOD 4] := by
    rw [Nat.ModEq] at h2 ⊢
    omega
  have h3 : closedMeanderCount (2 * r + 1) ≡ 2 * Fintype.card (NormUnexposed r) [MOD 4] :=
    closedMeanderCount_odd_mod_four_eq_two_mul_normUnexposed r (by omega)
  have heq : 2 * (r + 1) - 1 = 2 * r + 1 := by omega
  rw [heq]
  exact (h1.trans h2').trans h3.symm

/-- `Semi(1) = 1`. -/
theorem semiMeanderCount_one : semiMeanderCount 1 = 1 := by
  have hcard : Fintype.card (SemiMeander 1) = 1 := by
    refine Fintype.card_eq_one_iff.mpr ?_
    refine ⟨⟨rainbow 1, ?_⟩, ?_⟩
    · intro x y
      fin_cases x <;> fin_cases y
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single (Or.inl rfl)
      · exact Relation.ReflTransGen.single (Or.inl rfl)
      · exact Relation.ReflTransGen.refl
    · intro ⟨P, _⟩
      apply Subtype.ext
      apply NCMatching.ext
      funext i
      have hne := P.no_fixed i
      fin_cases i
      · have hlt := (P.toFun ⟨0, by omega⟩).isLt
        have hval : (P.toFun ⟨0, by omega⟩).val ≠ 0 := fun h => hne (Fin.ext h)
        have h1 : (P.toFun ⟨0, by omega⟩).val = 1 := by omega
        exact Fin.ext h1
      · have hlt := (P.toFun ⟨1, by omega⟩).isLt
        have hval : (P.toFun ⟨1, by omega⟩).val ≠ 1 := fun h => hne (Fin.ext h)
        have h0 : (P.toFun ⟨1, by omega⟩).val = 0 := by omega
        exact Fin.ext h0
  simp [semiMeanderCount, hcard]

/-- `Semi(2) = 1`. -/
theorem semiMeanderCount_two : semiMeanderCount 2 = 1 := by
  let P₀ : NCMatching 2 :=
    { toFun := fun i => ⟨if i.val % 2 = 0 then i.val + 1 else i.val - 1, by
        have := i.isLt; split <;> omega⟩
      involutive := by
        intro i; apply Fin.ext; dsimp only; have := i.isLt
        by_cases h : i.val % 2 = 0
        · have h1 : (i.val + 1) % 2 ≠ 0 := by omega
          simp [h, h1]
        · have h1 : (i.val - 1) % 2 = 0 := by omega
          simp [h, h1]; omega
      no_fixed := by
        intro i h; have hv := congrArg Fin.val h; dsimp only at hv; split at hv <;> omega
      noncrossing := by
        intro a b c d hab hbc hcd hac _
        have ha : a.val = 0 := by omega
        have hc : c.val = 2 := by omega
        have hv := congrArg Fin.val hac
        dsimp only at hv
        rw [ha, hc] at hv
        norm_num at hv }
  have hP₀_conn : IsOverlayConnected P₀.toFun (rainbow 2).toFun := by
    have step01 : Relation.ReflTransGen (fun u v => v = P₀.toFun u ∨ v = (rainbow 2).toFun u)
        ⟨0, by omega⟩ ⟨1, by omega⟩ := Relation.ReflTransGen.single (Or.inl rfl)
    have step12 : Relation.ReflTransGen (fun u v => v = P₀.toFun u ∨ v = (rainbow 2).toFun u)
        ⟨1, by omega⟩ ⟨2, by omega⟩ := Relation.ReflTransGen.single (Or.inr rfl)
    have step23 : Relation.ReflTransGen (fun u v => v = P₀.toFun u ∨ v = (rainbow 2).toFun u)
        ⟨2, by omega⟩ ⟨3, by omega⟩ := Relation.ReflTransGen.single (Or.inl rfl)
    have step30 : Relation.ReflTransGen (fun u v => v = P₀.toFun u ∨ v = (rainbow 2).toFun u)
        ⟨3, by omega⟩ ⟨0, by omega⟩ := Relation.ReflTransGen.single (Or.inr rfl)
    intro x y
    fin_cases x <;> fin_cases y
    · exact Relation.ReflTransGen.refl
    · exact step01
    · exact step01.trans step12
    · exact (step01.trans step12).trans step23
    · exact (step12.trans step23).trans step30
    · exact Relation.ReflTransGen.refl
    · exact step12
    · exact step12.trans step23
    · exact step23.trans step30
    · exact (step23.trans step30).trans step01
    · exact Relation.ReflTransGen.refl
    · exact step23
    · exact step30
    · exact step30.trans step01
    · exact (step30.trans step01).trans step12
    · exact Relation.ReflTransGen.refl
  have hcard : Fintype.card (SemiMeander 2) = 1 := by
    refine Fintype.card_eq_one_iff.mpr ⟨⟨P₀, hP₀_conn⟩, ?_⟩
    intro ⟨P, hP⟩
    apply Subtype.ext
    have h0 : P.toFun ⟨0, by omega⟩ = ⟨1, by omega⟩ ∨ P.toFun ⟨0, by omega⟩ = ⟨3, by omega⟩ := by
      have hp : (P.toFun ⟨0, by omega⟩).val % 2 ≠ 0 := by simpa using P.parity_ne ⟨0, by omega⟩
      have hlt := (P.toFun ⟨0, by omega⟩).isLt
      have : (P.toFun ⟨0, by omega⟩).val = 1 ∨ (P.toFun ⟨0, by omega⟩).val = 3 := by omega
      rcases this with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rcases h0 with h01 | h03
    · apply NCMatching.ext
      funext i
      have h10 : P.toFun ⟨1, by omega⟩ = ⟨0, by omega⟩ := by rw [← h01, P.involutive]
      have h23 : P.toFun ⟨2, by omega⟩ = ⟨3, by omega⟩ := by
        have hp : (P.toFun ⟨2, by omega⟩).val % 2 ≠ 0 := by simpa using P.parity_ne ⟨2, by omega⟩
        have hlt := (P.toFun ⟨2, by omega⟩).isLt
        have hne1 : P.toFun ⟨2, by omega⟩ ≠ ⟨1, by omega⟩ := by
          intro h
          have := congrArg P.toFun h
          rw [P.involutive, h10] at this
          have hv := congrArg Fin.val this
          dsimp at hv
          omega
        apply Fin.ext
        have hne1' : (P.toFun ⟨2, by omega⟩).val ≠ 1 := fun hv => hne1 (Fin.ext hv)
        have h3 : (P.toFun ⟨2, by omega⟩).val = 3 := by omega
        exact h3
      have h32 : P.toFun ⟨3, by omega⟩ = ⟨2, by omega⟩ := by rw [← h23, P.involutive]
      fin_cases i
      · exact h01
      · exact h10
      · exact h23
      · exact h32
    · exfalso
      have hne03 : (⟨0, by omega⟩ : Fin (2 * 2)) ≠ ⟨3, by omega⟩ := by
        intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
      have h2eq := hP.card_eq_two_of_shared P.involutive (rainbow 2).involutive hne03 h03 rfl
      omega
  simp [semiMeanderCount, hcard]

/-- `|NormDisk 1| = 1`. -/
private theorem normDisk_one_card : Fintype.card (NormDisk 1) = 1 := by
  let Q₀ : NCDefectMatching 1 :=
    { toFun := fun i => ⟨if i.val = 0 then 1 else if i.val = 1 then 0 else 2, by
        split <;> (try split) <;> omega⟩
      defect := ⟨2, by omega⟩
      involutive := by
        intro i; apply Fin.ext; dsimp only; have := i.isLt
        by_cases h0 : i.val = 0
        · simp [h0]
        · by_cases h1 : i.val = 1
          · simp [h1]
          · simp [h0, h1]; omega
      fixed_iff := by
        intro i; constructor <;> intro h
        · have hv := congrArg Fin.val h; dsimp only at hv; have := i.isLt
          apply Fin.ext; dsimp
          by_cases h0 : i.val = 0
          · simp [h0] at hv
          · by_cases h1 : i.val = 1
            · simp [h1] at hv
            · omega
        · subst h; rfl
      noncrossing := by intro a b c d hab hbc hcd; omega }
  have hQ₀_conn : IsOverlayConnected Q₀.toFun (oddRainbow 1) := by
    have s01 : Relation.ReflTransGen (fun u v => v = Q₀.toFun u ∨ v = oddRainbow 1 u)
        ⟨0, by omega⟩ ⟨1, by omega⟩ := Relation.ReflTransGen.single (Or.inl rfl)
    have s10 : Relation.ReflTransGen (fun u v => v = Q₀.toFun u ∨ v = oddRainbow 1 u)
        ⟨1, by omega⟩ ⟨0, by omega⟩ := Relation.ReflTransGen.single (Or.inl rfl)
    have s02 : Relation.ReflTransGen (fun u v => v = Q₀.toFun u ∨ v = oddRainbow 1 u)
        ⟨0, by omega⟩ ⟨2, by omega⟩ := Relation.ReflTransGen.single (Or.inr rfl)
    have s20 : Relation.ReflTransGen (fun u v => v = Q₀.toFun u ∨ v = oddRainbow 1 u)
        ⟨2, by omega⟩ ⟨0, by omega⟩ := Relation.ReflTransGen.single (Or.inr rfl)
    intro x y
    fin_cases x <;> fin_cases y
    · exact Relation.ReflTransGen.refl
    · exact s01
    · exact s02
    · exact s10
    · exact Relation.ReflTransGen.refl
    · exact s10.trans s02
    · exact s20
    · exact s20.trans s01
    · exact Relation.ReflTransGen.refl
  have hnorm0 : DiskDiagram.isNormalized (⟨Q₀, hQ₀_conn⟩ : DiskDiagram 1) := by
    dsimp [DiskDiagram.isNormalized, Q₀]; omega
  refine Fintype.card_eq_one_iff.mpr ⟨⟨⟨Q₀, hQ₀_conn⟩, hnorm0⟩, ?_⟩
  intro ⟨⟨Q, _⟩, hnorm⟩
  apply Subtype.ext
  apply Subtype.ext
  have hdef : Q.defect = ⟨2, by omega⟩ := by
    apply Fin.ext
    have h1 : 1 < Q.defect.val := hnorm
    have h2 := Q.defect.isLt
    dsimp
    omega
  apply NCDefectMatching.ext _ hdef
  funext i
  have hf2 : Q.toFun ⟨2, by omega⟩ = ⟨2, by omega⟩ := (Q.fixed_iff _).mpr hdef.symm
  have hne0 : Q.toFun ⟨0, by omega⟩ ≠ ⟨0, by omega⟩ := by
    intro h
    have hEq := (Q.fixed_iff _).mp h
    rw [hdef] at hEq
    have hv := congrArg Fin.val hEq
    dsimp at hv
    omega
  have hne2 : Q.toFun ⟨0, by omega⟩ ≠ ⟨2, by omega⟩ := by
    intro h
    have hEq := congrArg Q.toFun h
    rw [Q.involutive, hf2] at hEq
    have hv := congrArg Fin.val hEq
    dsimp at hv
    omega
  have h01 : Q.toFun ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
    apply Fin.ext
    have hlt := (Q.toFun ⟨0, by omega⟩).isLt
    have h0 : (Q.toFun ⟨0, by omega⟩).val ≠ 0 := fun hv => hne0 (Fin.ext hv)
    have h2 : (Q.toFun ⟨0, by omega⟩).val ≠ 2 := fun hv => hne2 (Fin.ext hv)
    have h1 : (Q.toFun ⟨0, by omega⟩).val = 1 := by omega
    exact h1
  have h10 : Q.toFun ⟨1, by omega⟩ = ⟨0, by omega⟩ := by rw [← h01, Q.involutive]
  fin_cases i
  · exact h01
  · exact h10
  · exact hf2

/-- `Semi(3) ≡ 2 [MOD 4]`. -/
theorem semiMeanderCount_three_mod_four : semiMeanderCount 3 ≡ 2 [MOD 4] := by
  have h := semiMeanderCount_odd_mod_four_eq_two_mul_normDisk 1 (by omega)
  norm_num only at h
  rw [normDisk_one_card] at h
  exact h

/-- `Closed(3) ≡ 0 [MOD 4]`. -/
theorem closedMeanderCount_three_mod_four : closedMeanderCount 3 ≡ 0 [MOD 4] := by
  have h := closedMeanderCount_odd_bridge_mod_four 1 (by omega)
  norm_num only at h
  have h1 : semiMeanderCount 3 + closedMeanderCount 2 ≡ 2 + 2 [MOD 4] :=
    semiMeanderCount_three_mod_four.add (by rw [closedMeanderCount_two])
  exact (h.trans h1).trans (by decide)

/-- `Semi(5) ≡ 2 [MOD 4]`. -/
theorem semiMeanderCount_five_mod_four : semiMeanderCount 5 ≡ 2 [MOD 4] := by
  have h1 := semiMeanderCount_odd_mod_four_eq_two_mul_normDisk 2 (by omega)
  norm_num only at h1
  have h2 := normDisk_succ_card_mod_two 1 (by omega)
  norm_num only at h2
  rw [markedDiagram_card_one] at h2
  have h3 := closedMeanderCount_odd_mod_four_eq_two_mul_normUnexposed 1 (by omega)
  norm_num only at h3
  have hnu : 2 * Fintype.card (NormUnexposed 1) ≡ 0 [MOD 4] :=
    h3.symm.trans closedMeanderCount_three_mod_four
  have h2' : 2 * Fintype.card (NormDisk 2) ≡ 2 * (1 + Fintype.card (NormUnexposed 1)) [MOD 4] := by
    rw [Nat.ModEq] at h2 ⊢
    omega
  have h4 : 2 * (1 + Fintype.card (NormUnexposed 1)) ≡ 2 [MOD 4] := by
    have heq :
        2 * (1 + Fintype.card (NormUnexposed 1)) = 2 + 2 * Fintype.card (NormUnexposed 1) := by
      ring
    rw [heq]
    exact hnu.add_left 2
  exact (h1.trans h2').trans h4

/-- `Closed(5) ≡ 2 [MOD 4]`. -/
theorem closedMeanderCount_five_mod_four : closedMeanderCount 5 ≡ 2 [MOD 4] := by
  have h := closedMeanderCount_odd_bridge_mod_four 2 (by omega)
  norm_num only at h
  have h1 : semiMeanderCount 5 + closedMeanderCount 3 ≡ 2 + 0 [MOD 4] :=
    semiMeanderCount_five_mod_four.add closedMeanderCount_three_mod_four
  exact h.trans h1

/-- `isPowTwo (2 * n) = isPowTwo n` for `n ≥ 1`. -/
private theorem isPowTwo_two_mul {n : ℕ} (_hn : 1 ≤ n) : isPowTwo (2 * n) = isPowTwo n := by
  apply Bool.eq_iff_iff.mpr
  simp only [isPowTwo_iff]
  constructor
  · rintro ⟨a, ha⟩
    cases a with
    | zero => simp at ha
    | succ a => exact ⟨a, by rw [pow_succ'] at ha; omega⟩
  · rintro ⟨a, ha⟩
    exact ⟨a + 1, by rw [pow_succ', ha]⟩

/-- Any odd integer `> 1` is not a power of two. -/
private theorem isPowTwo_odd_false {n : ℕ} (hgt : 1 < n) (hodd : n % 2 = 1) :
    isPowTwo n = false := by
  rw [Bool.eq_false_iff, ne_eq, isPowTwo_iff]
  rintro ⟨a, ha⟩
  cases a with
  | zero => simp at ha; omega
  | succ a =>
    have : 2 ∣ 2 ^ (a + 1) := ⟨2 ^ a, by rw [pow_succ']⟩
    rw [← ha] at this
    omega

/-- Any `4j + 2` with `j ≥ 1` is not a power of two. -/
private theorem isPowTwo_four_mul_add_two_false {j : ℕ} (hj : 1 ≤ j) :
    isPowTwo (4 * j + 2) = false := by
  rw [Bool.eq_false_iff, ne_eq, isPowTwo_iff]
  rintro ⟨a, ha⟩
  cases a with
  | zero => simp at ha
  | succ a =>
    cases a with
    | zero => simp at ha; omega
    | succ a =>
      have : 4 ∣ 2 ^ (a + 2) := ⟨2 ^ a, by rw [pow_add]; ring⟩
      rw [← ha] at this
      omega

/-- The closed-form formula `closedMod4Formula` satisfies the odd recurrence
`C(2m+1) ≡ C(2m-1) + C(m+1) [MOD 4]` for every `m ≥ 3`. -/
private theorem closedMod4Formula_odd_step (m : ℕ) (hm : 3 ≤ m) :
    closedMod4Formula (2 * m + 1) ≡
      closedMod4Formula (2 * m - 1) + closedMod4Formula (m + 1) [MOD 4] := by
  have hm_ne0 : m ≠ 0 := by omega
  have h2m1'_ne1 : 2 * m - 1 ≠ 1 := by omega
  have h2m1'_odd : (2 * m - 1) % 2 ≠ 0 := by omega
  have hm1_ne1 : m + 1 ≠ 1 := by omega
  have hdiv1 : (2 * m + 1) / 2 = m := by omega
  have hmod4 : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  rcases hmod4 with hr | hr | hr | hr
  · -- m = 4j, j ≥ 1
    set j := m / 4 with hj_def
    have hj : 1 ≤ j := by omega
    have hL : closedMod4Formula (2 * m + 1) = 2 * (mersenneOddPart j).toNat := by
      unfold closedMod4Formula
      have h8 : (2 * m + 1) / 8 = j := by omega
      simp [hm_ne0, hdiv1, hr, h8]
    have hR1 : closedMod4Formula (2 * m - 1) = 0 := by
      unfold closedMod4Formula
      have hdiv_mod : (2 * m - 1) / 2 % 4 = 3 := by omega
      simp [h2m1'_ne1, h2m1'_odd, hdiv_mod]
    have hR2 : closedMod4Formula (m + 1) = 2 * (mersenneOddPart j).toNat := by
      have hodd : (m + 1) % 2 ≠ 0 := by omega
      unfold closedMod4Formula
      have hj_par : j % 2 = 0 ∨ j % 2 = 1 := by omega
      rcases hj_par with hje | hjo
      · have hlt : (m + 1) / 2 % 4 < 2 := by omega
        have h8 : (m + 1) / 8 = j / 2 := by omega
        have hj_eq : j = 2 * (j / 2) := by omega
        simp only [hm1_ne1, ↓reduceIte, hodd, hlt, h8]
        rw [← mersenneOddPart_two_mul (j / 2), ← hj_eq]
      · have heq2 : (m + 1) / 2 % 4 = 2 := by omega
        have h8 : (m + 1) / 8 + 1 = (j + 1) / 2 := by omega
        have hj_eq : 2 * ((j + 1) / 2) - 1 = j := by omega
        simp only [hm1_ne1, ↓reduceIte, hodd, heq2, Nat.reduceLT, h8]
        rw [← mersenneOddPart_two_mul_sub_one (j := (j + 1) / 2) (by omega), hj_eq]
    rw [hL, hR1, hR2, zero_add]
  · -- m = 4j + 1, j ≥ 1
    set j := m / 4 with hj_def
    have hj : 1 ≤ j := by omega
    have hL : closedMod4Formula (2 * m + 1) = 2 * (mersenneOddPart j).toNat := by
      unfold closedMod4Formula
      have h8 : (2 * m + 1) / 8 = j := by omega
      simp [hm_ne0, hdiv1, hr, h8]
    have hR1 : closedMod4Formula (2 * m - 1) = 2 * (mersenneOddPart j).toNat := by
      unfold closedMod4Formula
      have hdiv_mod : (2 * m - 1) / 2 % 4 = 0 := by omega
      have h8 : (2 * m - 1) / 8 = j := by omega
      simp [h2m1'_ne1, h2m1'_odd, hdiv_mod, h8]
    have hR2 : closedMod4Formula (m + 1) = 0 := by
      have hmeq : m + 1 = 4 * j + 2 := by omega
      rw [hmeq]
      unfold closedMod4Formula
      have h4ne1 : 4 * j + 2 ≠ 1 := by omega
      have h4ev : (4 * j + 2) % 2 = 0 := by omega
      simp [h4ne1, h4ev, isPowTwo_four_mul_add_two_false hj]
    rw [hL, hR1, hR2, add_zero]
  · -- m = 4j + 2, j ≥ 1
    set j := m / 4 with hj_def
    have hj : 1 ≤ j := by omega
    have hL : closedMod4Formula (2 * m + 1) = 2 * (isPowTwo (j + 1)).toNat := by
      unfold closedMod4Formula
      have h8 : (2 * m + 1) / 8 = j := by omega
      simp [hm_ne0, hdiv1, hr, h8]
    have hR1 : closedMod4Formula (2 * m - 1) = 2 * (mersenneOddPart j).toNat := by
      unfold closedMod4Formula
      have hdiv_mod : (2 * m - 1) / 2 % 4 = 1 := by omega
      have h8 : (2 * m - 1) / 8 = j := by omega
      simp [h2m1'_ne1, h2m1'_odd, hdiv_mod, h8]
    have hodd : (m + 1) % 2 ≠ 0 := by omega
    have hj_par : j % 2 = 0 ∨ j % 2 = 1 := by omega
    rcases hj_par with hje | hjo
    · have hP : isPowTwo (j + 1) = false := isPowTwo_odd_false (by omega) (by omega)
      have hR2 : closedMod4Formula (m + 1) = 2 * (mersenneOddPart j).toNat := by
        unfold closedMod4Formula
        have hlt : (m + 1) / 2 % 4 < 2 := by omega
        have h8 : (m + 1) / 8 = j / 2 := by omega
        have hj_eq : j = 2 * (j / 2) := by omega
        simp only [hm1_ne1, ↓reduceIte, hodd, hlt, h8]
        rw [← mersenneOddPart_two_mul (j / 2), ← hj_eq]
      rw [hL, hR1, hR2, hP, Nat.ModEq]
      cases mersenneOddPart j <;> decide
    · have hR2 : closedMod4Formula (m + 1) = 0 := by
        unfold closedMod4Formula
        have h3 : (m + 1) / 2 % 4 = 3 := by omega
        simp [hm_ne0, hodd, h3]
      have hDP : mersenneOddPart j = isPowTwo (j + 1) := by
        have h1 : j = 2 * ((j + 1) / 2) - 1 := by omega
        have h2 : j + 1 = 2 * ((j + 1) / 2) := by omega
        calc mersenneOddPart j
            = mersenneOddPart (2 * ((j + 1) / 2) - 1) := by rw [← h1]
          _ = isPowTwo ((j + 1) / 2) := mersenneOddPart_two_mul_sub_one (by omega)
          _ = isPowTwo (2 * ((j + 1) / 2)) := (isPowTwo_two_mul (by omega)).symm
          _ = isPowTwo (j + 1) := by rw [← h2]
      rw [hL, hR1, hR2, hDP, add_zero]
  · -- m = 4j + 3, j ≥ 0
    set j := m / 4 with hj_def
    have hL : closedMod4Formula (2 * m + 1) = 0 := by
      unfold closedMod4Formula
      simp [hm_ne0, hdiv1, hr]
    have hR1 : closedMod4Formula (2 * m - 1) = 2 * (isPowTwo (j + 1)).toNat := by
      unfold closedMod4Formula
      have hdiv_mod : (2 * m - 1) / 2 % 4 = 2 := by omega
      have h8 : (2 * m - 1) / 8 = j := by omega
      simp [h2m1'_ne1, h2m1'_odd, hdiv_mod, h8]
    have hR2 : closedMod4Formula (m + 1) = 2 * (isPowTwo (j + 1)).toNat := by
      have hev : (m + 1) % 2 = 0 := by omega
      have h4 : m + 1 = 2 * (2 * (j + 1)) := by omega
      unfold closedMod4Formula
      simp only [hm1_ne1, ↓reduceIte, hev]
      rw [h4, isPowTwo_two_mul (by omega), isPowTwo_two_mul (by omega)]
    rw [hL, hR1, hR2, Nat.ModEq]
    cases isPowTwo (j + 1) <;> decide

/-- **Theorem B(1) (Complete Closed Meanders Modulo 4).**
For every `n : ℕ`, `closedMeanderCount n ≡ closedMod4Formula n [MOD 4]`. -/
theorem closedMeanderCount_mod_four (n : ℕ) :
    closedMeanderCount n ≡ closedMod4Formula n [MOD 4] := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      have hL : closedMeanderCount 0 = 0 := rfl
      have hR : closedMod4Formula 0 = 0 := by decide
      rw [hL, hR]
    by_cases hn1 : n = 1
    · subst hn1; rw [closedMeanderCount_one]; decide
    by_cases hev : n % 2 = 0
    · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
      have hm : 1 ≤ m := by omega
      have h := closedMeanderCount_even_mod_four m hm
      have hf : closedMod4Formula (2 * m) = if isPowTwo (2 * m) = true then 2 else 0 := by
        unfold closedMod4Formula
        have hne1 : 2 * m ≠ 1 := by omega
        have hev2 : (2 * m) % 2 = 0 := by omega
        simp only [hne1, ↓reduceIte, hev2]
        cases isPowTwo (2 * m) <;> simp
      rw [hf]
      exact h
    · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
      by_cases hm1 : m = 1
      · subst hm1
        have h3 := closedMeanderCount_three_mod_four
        have hf : closedMod4Formula 3 = 0 := by decide
        rw [hf]; exact h3
      by_cases hm2 : m = 2
      · subst hm2
        have h5 := closedMeanderCount_five_mod_four
        have hf : closedMod4Formula 5 = 2 := by decide
        rw [hf]; exact h5
      have hm3 : 3 ≤ m := by omega
      have hbridge := closedMeanderCount_odd_bridge_mod_four m (by omega)
      have hshift := odd_meander_shift_congruence m hm3
      have hrec : closedMeanderCount (2 * m + 1) ≡
          closedMeanderCount (2 * m - 1) + closedMeanderCount (m + 1) [MOD 4] :=
        hbridge.trans (hshift.add_right _)
      have ih1 := ih (2 * m - 1) (by omega)
      have ih2 := ih (m + 1) (by omega)
      have hstep := closedMod4Formula_odd_step m hm3
      exact (hrec.trans (ih1.add ih2)).trans hstep.symm

/-- For every odd `n = 2 * m + 1` with `m ≥ 3`,
`semiMod4Formula (2 * m + 1) = closedMod4Formula (2 * m - 1)`. -/
private theorem semiMod4Formula_odd_eq_closed (m : ℕ) (hm : 3 ≤ m) :
    semiMod4Formula (2 * m + 1) = closedMod4Formula (2 * m - 1) := by
  have hge7 : ¬ 2 * m + 1 < 7 := by omega
  have hne1 : 2 * m - 1 ≠ 1 := by omega
  have hodd : (2 * m - 1) % 2 ≠ 0 := by omega
  have hmod4 : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  rcases hmod4 with hr | hr | hr | hr
  · have h8 : (2 * m + 1) % 8 = 1 := by omega
    have h4 : (2 * m - 1) / 2 % 4 = 3 := by omega
    unfold semiMod4Formula closedMod4Formula
    simp [hge7, h8, hne1, hodd, h4]
  · have h8 : (2 * m + 1) % 8 = 3 := by omega
    have h4 : (2 * m - 1) / 2 % 4 = 0 := by omega
    have hq : (2 * m + 1) / 8 = (2 * m - 1) / 8 := by omega
    unfold semiMod4Formula closedMod4Formula
    simp [hge7, h8, hne1, hodd, h4, hq]
  · have h8 : (2 * m + 1) % 8 = 5 := by omega
    have h4 : (2 * m - 1) / 2 % 4 = 1 := by omega
    have hq : (2 * m + 1) / 8 = (2 * m - 1) / 8 := by omega
    unfold semiMod4Formula closedMod4Formula
    simp [hge7, h8, hne1, hodd, h4, hq]
  · have h8 : (2 * m + 1) % 8 = 7 := by omega
    have h4 : (2 * m - 1) / 2 % 4 = 2 := by omega
    unfold semiMod4Formula closedMod4Formula
    simp only [hge7, ↓reduceIte, h8, hne1, hodd, h4, Nat.reduceLT]
    have h2 : 2 * m + 1 + 1 = 2 * (2 * (2 * ((2 * m - 1) / 8 + 1))) := by omega
    rw [h2, isPowTwo_two_mul (by omega), isPowTwo_two_mul (by omega), isPowTwo_two_mul (by omega)]

/-- Unified `4h + i` formulas for `semiMod4Formula` (`h ≥ 1`), used for the even Semi induction. -/
private theorem semiMod4Formula_four_mul_add_zero {h : ℕ} (hh : 1 ≤ h) :
    semiMod4Formula (4 * h) = 2 * (mersenneOddPart (h - 1)).toNat := by
  by_cases h1 : h = 1
  · subst h1; decide
  have hge7 : ¬ 4 * h < 7 := by omega
  have hpar : h % 2 = 0 ∨ h % 2 = 1 := by omega
  rcases hpar with he | ho
  · have h8 : (4 * h) % 8 = 0 := by omega
    unfold semiMod4Formula
    simp only [hge7, ↓reduceIte, h8]
    have h4h : 4 * h = 2 * (2 * (2 * (h / 2))) := by omega
    have hh1 : h - 1 = 2 * (h / 2) - 1 := by omega
    rw [h4h, isPowTwo_two_mul (by omega), isPowTwo_two_mul (by omega),
      isPowTwo_two_mul (by omega), hh1, mersenneOddPart_two_mul_sub_one (by omega)]
  · have h8 : (4 * h) % 8 = 4 := by omega
    have hq : 4 * h / 8 = (h - 1) / 2 := by omega
    have hh1 : h - 1 = 2 * ((h - 1) / 2) := by omega
    unfold semiMod4Formula
    simp only [hge7, ↓reduceIte, h8, hq]
    rw [← mersenneOddPart_two_mul ((h - 1) / 2), ← hh1]

private theorem semiMod4Formula_four_mul_add_one {h : ℕ} (hh : 1 ≤ h) :
    semiMod4Formula (4 * h + 1) ≡
      2 * (mersenneOddPart (h - 1)).toNat + 2 * (isPowTwo h).toNat [MOD 4] := by
  by_cases h1 : h = 1
  · subst h1; decide
  have hge7 : ¬ 4 * h + 1 < 7 := by omega
  have hpar : h % 2 = 0 ∨ h % 2 = 1 := by omega
  rcases hpar with he | ho
  · have h8 : (4 * h + 1) % 8 = 1 := by omega
    have hL : semiMod4Formula (4 * h + 1) = 0 := by unfold semiMod4Formula; simp [hge7, h8]
    have hDP : mersenneOddPart (h - 1) = isPowTwo h := by
      have hh1 : h - 1 = 2 * (h / 2) - 1 := by omega
      have hh2 : h = 2 * (h / 2) := by omega
      rw [hh1, mersenneOddPart_two_mul_sub_one (by omega)]
      conv_rhs => rw [hh2]
      exact (isPowTwo_two_mul (by omega)).symm
    rw [hL, hDP, Nat.ModEq]
    cases isPowTwo h <;> decide
  · have h8 : (4 * h + 1) % 8 = 5 := by omega
    have hq : (4 * h + 1) / 8 = (h - 1) / 2 := by omega
    have hh1 : h - 1 = 2 * ((h - 1) / 2) := by omega
    have hP : isPowTwo h = false := isPowTwo_odd_false (by omega) ho
    have hL : semiMod4Formula (4 * h + 1) = 2 * (mersenneOddPart (h - 1)).toNat := by
      unfold semiMod4Formula
      simp only [hge7, ↓reduceIte, h8, hq]
      rw [← mersenneOddPart_two_mul ((h - 1) / 2), ← hh1]
    rw [hL, hP]
    simp only [Bool.toNat_false, mul_zero, add_zero, Nat.ModEq.refl]

private theorem semiMod4Formula_four_mul_add_two {h : ℕ} (hh : 1 ≤ h) :
    semiMod4Formula (4 * h + 2) = 2 * (mersenneOddPart (h - 1)).toNat := by
  by_cases h1 : h = 1
  · subst h1; decide
  have hge7 : ¬ 4 * h + 2 < 7 := by omega
  have hpar : h % 2 = 0 ∨ h % 2 = 1 := by omega
  rcases hpar with he | ho
  · have h8 : (4 * h + 2) % 8 = 2 := by omega
    unfold semiMod4Formula
    simp only [hge7, ↓reduceIte, h8]
    have h4h : 4 * h + 2 - 2 = 2 * (2 * (2 * (h / 2))) := by omega
    have hh1 : h - 1 = 2 * (h / 2) - 1 := by omega
    rw [h4h, isPowTwo_two_mul (by omega), isPowTwo_two_mul (by omega),
      isPowTwo_two_mul (by omega), hh1, mersenneOddPart_two_mul_sub_one (by omega)]
  · have h8 : (4 * h + 2) % 8 = 6 := by omega
    have hq : (4 * h + 2) / 8 = (h - 1) / 2 := by omega
    have hh1 : h - 1 = 2 * ((h - 1) / 2) := by omega
    unfold semiMod4Formula
    simp only [hge7, ↓reduceIte, h8, hq]
    rw [← mersenneOddPart_two_mul ((h - 1) / 2), ← hh1]

private theorem semiMod4Formula_four_mul_add_three {h : ℕ} (hh : 1 ≤ h) :
    semiMod4Formula (4 * h + 3) = 2 * (mersenneOddPart h).toNat := by
  have hge7 : ¬ 4 * h + 3 < 7 := by omega
  have hpar : h % 2 = 0 ∨ h % 2 = 1 := by omega
  rcases hpar with he | ho
  · have h8 : (4 * h + 3) % 8 = 3 := by omega
    have hq : (4 * h + 3) / 8 = h / 2 := by omega
    have hh2 : h = 2 * (h / 2) := by omega
    unfold semiMod4Formula
    simp only [hge7, ↓reduceIte, h8, hq]
    rw [← mersenneOddPart_two_mul (h / 2), ← hh2]
  · have h8 : (4 * h + 3) % 8 = 7 := by omega
    unfold semiMod4Formula
    simp only [hge7, ↓reduceIte, h8]
    have h4h : 4 * h + 3 + 1 = 2 * (2 * (2 * ((h + 1) / 2))) := by omega
    have hh1 : h = 2 * ((h + 1) / 2) - 1 := by omega
    rw [h4h, isPowTwo_two_mul (by omega), isPowTwo_two_mul (by omega),
      isPowTwo_two_mul (by omega)]
    conv_rhs => rw [hh1]
    rw [mersenneOddPart_two_mul_sub_one (by omega)]

/-- The closed-form formula `semiMod4Formula` satisfies the even semi-meander recurrence
`S(2b) ≡ (b/2 + 1) * S(b) + S(b + 1) [MOD 4]` for every `b ≥ 2`. -/
private theorem semiMod4Formula_even_step (b : ℕ) (hb : 2 ≤ b) :
    semiMod4Formula (2 * b) ≡
      (b / 2 + 1) * semiMod4Formula b + semiMod4Formula (b + 1) [MOD 4] := by
  by_cases hb2 : b = 2
  · subst hb2; decide
  by_cases hb3 : b = 3
  · subst hb3; decide
  set h := b / 4 with hh_def
  have hh : 1 ≤ h := by omega
  have hmod : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
  rcases hmod with hr | hr | hr | hr
  · have hb_eq : b = 4 * h := by omega
    have h2b_ge : ¬ 2 * b < 7 := by omega
    have h2b_8 : (2 * b) % 8 = 0 := by omega
    have hL : semiMod4Formula (2 * b) = 2 * (isPowTwo h).toNat := by
      unfold semiMod4Formula
      simp only [h2b_ge, ↓reduceIte, h2b_8]
      have h8h : 2 * b = 2 * (2 * (2 * h)) := by omega
      rw [h8h, isPowTwo_two_mul (by omega), isPowTwo_two_mul (by omega), isPowTwo_two_mul hh]
    have hs1 : semiMod4Formula b = 2 * (mersenneOddPart (h - 1)).toNat := by
      rw [hb_eq]; exact semiMod4Formula_four_mul_add_zero hh
    have hs2 : semiMod4Formula (b + 1) ≡
        2 * (mersenneOddPart (h - 1)).toNat + 2 * (isPowTwo h).toNat [MOD 4] := by
      rw [hb_eq]; exact semiMod4Formula_four_mul_add_one hh
    obtain ⟨q, hq⟩ : ∃ q, b / 2 + 1 = 2 * q + 1 := ⟨(b / 2 + 1) / 2, by omega⟩
    have hstep : (b / 2 + 1) * semiMod4Formula b + semiMod4Formula (b + 1) ≡
        (2 * q + 1) * (2 * (mersenneOddPart (h - 1)).toNat) +
          (2 * (mersenneOddPart (h - 1)).toNat + 2 * (isPowTwo h).toNat) [MOD 4] := by
      rw [hs1, hq]; exact hs2.add_left _
    refine Nat.ModEq.trans ?_ hstep.symm
    rw [hL, Nat.ModEq]
    cases mersenneOddPart (h - 1) <;> cases isPowTwo h <;> simp <;> omega
  · have hb_eq : b = 4 * h + 1 := by omega
    have h2b_ge : ¬ 2 * b < 7 := by omega
    have h2b_8 : (2 * b) % 8 = 2 := by omega
    have hL : semiMod4Formula (2 * b) = 2 * (isPowTwo h).toNat := by
      unfold semiMod4Formula
      simp only [h2b_ge, ↓reduceIte, h2b_8]
      have h8h : 2 * b - 2 = 2 * (2 * (2 * h)) := by omega
      rw [h8h, isPowTwo_two_mul (by omega), isPowTwo_two_mul (by omega), isPowTwo_two_mul hh]
    have hs1 : semiMod4Formula b ≡
        2 * (mersenneOddPart (h - 1)).toNat + 2 * (isPowTwo h).toNat [MOD 4] := by
      rw [hb_eq]; exact semiMod4Formula_four_mul_add_one hh
    have hs2 : semiMod4Formula (b + 1) = 2 * (mersenneOddPart (h - 1)).toNat := by
      have : b + 1 = 4 * h + 2 := by omega
      rw [this]; exact semiMod4Formula_four_mul_add_two hh
    obtain ⟨q, hq⟩ : ∃ q, b / 2 + 1 = 2 * q + 1 := ⟨(b / 2 + 1) / 2, by omega⟩
    have hstep1 : (b / 2 + 1) * semiMod4Formula b ≡
        (b / 2 + 1) * (2 * (mersenneOddPart (h - 1)).toNat + 2 * (isPowTwo h).toNat) [MOD 4] :=
      hs1.mul_left _
    have hstep2 : (b / 2 + 1) * semiMod4Formula b + semiMod4Formula (b + 1) ≡
        (b / 2 + 1) * (2 * (mersenneOddPart (h - 1)).toNat + 2 * (isPowTwo h).toNat) +
          2 * (mersenneOddPart (h - 1)).toNat [MOD 4] := by
      rw [hs2]; exact hstep1.add_right _
    refine Nat.ModEq.trans ?_ hstep2.symm
    rw [hL, hq, Nat.ModEq]
    cases mersenneOddPart (h - 1) <;> cases isPowTwo h <;> simp <;> omega
  · have hb_eq : b = 4 * h + 2 := by omega
    have h2b_ge : ¬ 2 * b < 7 := by omega
    have h2b_8 : (2 * b) % 8 = 4 := by omega
    have hq8 : 2 * b / 8 = h := by omega
    have hL : semiMod4Formula (2 * b) = 2 * (mersenneOddPart h).toNat := by
      unfold semiMod4Formula; simp [h2b_ge, h2b_8, hq8]
    have hs1 : semiMod4Formula b = 2 * (mersenneOddPart (h - 1)).toNat := by
      rw [hb_eq]; exact semiMod4Formula_four_mul_add_two hh
    have hs2 : semiMod4Formula (b + 1) = 2 * (mersenneOddPart h).toNat := by
      have : b + 1 = 4 * h + 3 := by omega
      rw [this]; exact semiMod4Formula_four_mul_add_three hh
    obtain ⟨q, hq⟩ : ∃ q, b / 2 + 1 = 2 * q := ⟨(b / 2 + 1) / 2, by omega⟩
    rw [hL, hs1, hs2, hq]
    have h4mul : 2 * q * (2 * (mersenneOddPart (h - 1)).toNat) =
        4 * (q * (mersenneOddPart (h - 1)).toNat) := by ring
    rw [h4mul, Nat.ModEq]
    omega
  · have hb_eq : b = 4 * h + 3 := by omega
    have h2b_ge : ¬ 2 * b < 7 := by omega
    have h2b_8 : (2 * b) % 8 = 6 := by omega
    have hq8 : 2 * b / 8 = h := by omega
    have hL : semiMod4Formula (2 * b) = 2 * (mersenneOddPart h).toNat := by
      unfold semiMod4Formula; simp [h2b_ge, h2b_8, hq8]
    have hs1 : semiMod4Formula b = 2 * (mersenneOddPart h).toNat := by
      rw [hb_eq]; exact semiMod4Formula_four_mul_add_three hh
    have hs2 : semiMod4Formula (b + 1) = 2 * (mersenneOddPart h).toNat := by
      have : b + 1 = 4 * (h + 1) := by omega
      rw [this, semiMod4Formula_four_mul_add_zero (by omega)]
      simp
    obtain ⟨q, hq⟩ : ∃ q, b / 2 + 1 = 2 * q := ⟨(b / 2 + 1) / 2, by omega⟩
    rw [hL, hs1, hs2, hq]
    have h4mul : 2 * q * (2 * (mersenneOddPart h).toNat) =
        4 * (q * (mersenneOddPart h).toNat) := by ring
    rw [h4mul, Nat.ModEq]
    omega

/-- **Theorem B(2) (Complete Semi-Meanders Modulo 4).**
For every `n : ℕ`, `semiMeanderCount n ≡ semiMod4Formula n [MOD 4]`. -/
theorem semiMeanderCount_mod_four (n : ℕ) :
    semiMeanderCount n ≡ semiMod4Formula n [MOD 4] := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      have hL : semiMeanderCount 0 = 0 := rfl
      have hR : semiMod4Formula 0 = 0 := by decide
      rw [hL, hR]
    by_cases hn1 : n = 1
    · subst hn1; rw [semiMeanderCount_one]; decide
    by_cases hn2 : n = 2
    · subst hn2; rw [semiMeanderCount_two]; decide
    by_cases hev : n % 2 = 0
    · obtain ⟨b, rfl⟩ : ∃ b, n = 2 * b := ⟨n / 2, by omega⟩
      have hb : 2 ≤ b := by omega
      have hrec := semiMeanderCount_even_rec_mod_four b hb
      have ih1 := ih b (by omega)
      have ih2 := ih (b + 1) (by omega)
      have hstep := semiMod4Formula_even_step b hb
      exact (hrec.trans ((ih1.mul_left _).add ih2)).trans hstep.symm
    · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
      by_cases hm1 : m = 1
      · subst hm1
        have h3 := semiMeanderCount_three_mod_four
        have hf : semiMod4Formula 3 = 2 := by decide
        rw [hf]; exact h3
      by_cases hm2 : m = 2
      · subst hm2
        have h5 := semiMeanderCount_five_mod_four
        have hf : semiMod4Formula 5 = 2 := by decide
        rw [hf]; exact h5
      have hm3 : 3 ≤ m := by omega
      have hshift := odd_meander_shift_congruence m hm3
      have hc := closedMeanderCount_mod_four (2 * m - 1)
      have hf := semiMod4Formula_odd_eq_closed m hm3
      rw [hf]
      exact hshift.trans hc

end ModuloFourMeanders
