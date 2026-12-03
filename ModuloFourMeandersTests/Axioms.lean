import ModuloFourMeanders

/-!
# Regression Checks and Axiom Snapshots

Build-time verification (`lake --wfail test`) checking small and frontier values of our
residue evaluators (skipping holdout orders 29 and 30) and recording exact `#print axioms`
output for every main public theorem.
-/

set_option linter.hashCommand false
set_option linter.style.longLine false

open ModuloFourMeanders

private lemma oddPart_eq_of_even {n : ℕ} (_h0 : n ≠ 0) (he : n % 2 = 0) :
    oddPart n = oddPart (n / 2) := by
  have h : n = 2 * (n / 2) := by omega
  conv_lhs => rw [h]
  exact oddPart_two_mul (n / 2)

private lemma oddPart_eq_of_odd {n : ℕ} (ho : n % 2 = 1) : oddPart n = n := by
  have h : n = 2 * (n / 2) + 1 := by omega
  conv_lhs => rw [h]
  rw [oddPart_two_mul_add_one, ← h]

local macro "eval_meander" : tactic =>
  `(tactic| (
    simp only [closedMod4Formula, semiMod4Formula, openMod4Formula, mersenneOddPart]
    repeat (first
      | rw [oddPart_zero]
      | rw [oddPart_eq_of_even (by decide) (by decide)]
      | rw [oddPart_eq_of_odd (by decide)])
    decide))

-- Exact small-order combinatorial sanity checks for Closed(1..3), Semi(1..3), and Open(1..4)
private def nc3OfFin : Fin 5 → NCMatching 3
  | ⟨0, _⟩ => ⟨![1, 0, 3, 2, 5, 4], by intro i; fin_cases i <;> rfl, by decide, by decide⟩
  | ⟨1, _⟩ => ⟨![1, 0, 5, 4, 3, 2], by intro i; fin_cases i <;> rfl, by decide, by decide⟩
  | ⟨2, _⟩ => ⟨![3, 2, 1, 0, 5, 4], by intro i; fin_cases i <;> rfl, by decide, by decide⟩
  | ⟨3, _⟩ => ⟨![5, 2, 1, 4, 3, 0], by intro i; fin_cases i <;> rfl, by decide, by decide⟩
  | ⟨4, _⟩ => ⟨![5, 4, 3, 2, 1, 0], by intro i; fin_cases i <;> rfl, by decide, by decide⟩

private def nc3ToFin (P : NCMatching 3) : Fin 5 :=
  if P 0 = 1 then (if P 2 = 3 then 0 else 1)
  else if P 0 = 3 then 2
  else if P 1 = 2 then 3 else 4

private lemma nc3_symm (P : NCMatching 3) {a b : Fin 6} (h : P a = b) : P b = a := by
  rw [← h, P.involutive]

private lemma nc3_even_partner (P : NCMatching 3) (a : Fin 6) (ha : a.val % 2 = 0) :
    P a = 1 ∨ P a = 3 ∨ P a = 5 := by
  have hp := P.parity_ne a
  rw [ha] at hp
  generalize P a = v at hp ⊢
  fin_cases v <;> simp_all

private lemma nc3_odd_partner (P : NCMatching 3) (a : Fin 6) (ha : a.val % 2 = 1) :
    P a = 0 ∨ P a = 2 ∨ P a = 4 := by
  have hp := P.parity_ne a
  rw [ha] at hp
  generalize P a = v at hp ⊢
  fin_cases v <;> simp_all

private theorem nc3_equiv_left (P : NCMatching 3) : nc3OfFin (nc3ToFin P) = P := by
  have hnc := P.noncrossing
  rcases nc3_even_partner P 0 rfl with h01 | h03 | h05
  · have h10 := nc3_symm P h01
    have h2 : P 2 = 3 ∨ P 2 = 5 := by
      rcases nc3_even_partner P 2 rfl with h | h | h
      · exact absurd (h10.symm.trans (nc3_symm P h)) (by decide)
      · exact Or.inl h
      · exact Or.inr h
    rcases h2 with h23 | h25
    · have h32 := nc3_symm P h23
      have h45 : P 4 = 5 := by
        rcases nc3_even_partner P 4 rfl with h | h | h
        · exact absurd (h10.symm.trans (nc3_symm P h)) (by decide)
        · exact absurd (h32.symm.trans (nc3_symm P h)) (by decide)
        · exact h
      have h54 := nc3_symm P h45
      have ht : nc3ToFin P = 0 := by simp [nc3ToFin, h01, h23]
      rw [ht]; ext i; fin_cases i <;> simp [nc3OfFin, h01, h10, h23, h32, h45, h54]
    · have h52 := nc3_symm P h25
      have h34 : P 3 = 4 := by
        rcases nc3_odd_partner P 3 rfl with h | h | h
        · exact absurd (h01.symm.trans (nc3_symm P h)) (by decide)
        · exact absurd (h25.symm.trans (nc3_symm P h)) (by decide)
        · exact h
      have h43 := nc3_symm P h34
      have ht : nc3ToFin P = 1 := by simp [nc3ToFin, h01, h25]
      rw [ht]; ext i; fin_cases i <;> simp [nc3OfFin, h01, h10, h25, h52, h34, h43]
  · have h30 := nc3_symm P h03
    have h12 : P 1 = 2 := by
      rcases nc3_odd_partner P 1 rfl with h | h | h
      · exact absurd (h03.symm.trans (nc3_symm P h)) (by decide)
      · exact h
      · exact absurd h (hnc 0 1 3 4 (by decide) (by decide) (by decide) h03)
    have h21 := nc3_symm P h12
    have h45 : P 4 = 5 := by
      rcases nc3_even_partner P 4 rfl with h | h | h
      · exact absurd (h12.symm.trans (nc3_symm P h)) (by decide)
      · exact absurd (h30.symm.trans (nc3_symm P h)) (by decide)
      · exact h
    have h54 := nc3_symm P h45
    have ht : nc3ToFin P = 2 := by simp [nc3ToFin, h03]
    rw [ht]; ext i; fin_cases i <;> simp [nc3OfFin, h03, h30, h12, h21, h45, h54]
  · have h50 := nc3_symm P h05
    have h1 : P 1 = 2 ∨ P 1 = 4 := by
      rcases nc3_odd_partner P 1 rfl with h | h | h
      · exact absurd (h05.symm.trans (nc3_symm P h)) (by decide)
      · exact Or.inl h
      · exact Or.inr h
    rcases h1 with h12 | h14
    · have h21 := nc3_symm P h12
      have h34 : P 3 = 4 := by
        rcases nc3_odd_partner P 3 rfl with h | h | h
        · exact absurd (h05.symm.trans (nc3_symm P h)) (by decide)
        · exact absurd (h21.symm.trans (nc3_symm P h)) (by decide)
        · exact h
      have h43 := nc3_symm P h34
      have ht : nc3ToFin P = 3 := by simp [nc3ToFin, h05, h12]
      rw [ht]; ext i; fin_cases i <;> simp [nc3OfFin, h05, h50, h12, h21, h34, h43]
    · have h41 := nc3_symm P h14
      have h23 : P 2 = 3 := by
        rcases nc3_even_partner P 2 rfl with h | h | h
        · exact absurd (h14.symm.trans (nc3_symm P h)) (by decide)
        · exact h
        · exact absurd (h50.symm.trans (nc3_symm P h)) (by decide)
      have h32 := nc3_symm P h23
      have ht : nc3ToFin P = 4 := by simp [nc3ToFin, h05, h14]
      rw [ht]; ext i; fin_cases i <;> simp [nc3OfFin, h05, h50, h14, h41, h23, h32]

private def nc3EquivFin5 : NCMatching 3 ≃ Fin 5 where
  toFun := nc3ToFin
  invFun := nc3OfFin
  left_inv := nc3_equiv_left
  right_inv := by intro i; fin_cases i <;> rfl

example : closedMeanderCount 1 = 1 := closedMeanderCount_one
example : closedMeanderCount 2 = 2 := closedMeanderCount_two
example : closedMeanderCount 3 = 8 := by
  have e : ClosedMeander 3 ≃ { p : Fin 5 × Fin 5 // IsOverlayConnected (nc3OfFin p.1) (nc3OfFin p.2) } :=
    (Equiv.prodCongr nc3EquivFin5 nc3EquivFin5).subtypeEquiv (fun pq => by
      simp [nc3EquivFin5, nc3_equiv_left])
  simpa [closedMeanderCount, Fintype.card_congr e] using (by decide :
    Fintype.card { p : Fin 5 × Fin 5 // IsOverlayConnected (nc3OfFin p.1) (nc3OfFin p.2) } = 8)
example : semiMeanderCount 1 = 1 := semiMeanderCount_one
example : semiMeanderCount 2 = 1 := semiMeanderCount_two
example : semiMeanderCount 3 = 2 := by
  have e : SemiMeander 3 ≃ { i : Fin 5 // IsOverlayConnected (nc3OfFin i) (rainbow 3) } :=
    nc3EquivFin5.subtypeEquiv (fun P => by simp [nc3EquivFin5, nc3_equiv_left])
  simpa [semiMeanderCount, Fintype.card_congr e] using (by decide :
    Fintype.card { i : Fin 5 // IsOverlayConnected (nc3OfFin i) (rainbow 3) } = 2)

-- Formula evaluation checks for Closed(n) mod 4 (1..7, 31..42, 117..133)
example : closedMod4Formula 0 = 0 := by eval_meander
example : closedMod4Formula 1 = 1 := by eval_meander
example : closedMod4Formula 2 = 2 := by eval_meander
example : closedMod4Formula 3 = 0 := by eval_meander
example : closedMod4Formula 4 = 2 := by eval_meander
example : closedMod4Formula 5 = 2 := by eval_meander
example : closedMod4Formula 6 = 0 := by eval_meander
example : closedMod4Formula 7 = 0 := by eval_meander
example : closedMod4Formula 31 = 0 := by eval_meander
example : closedMod4Formula 32 = 2 := by eval_meander
example : closedMod4Formula 33 = 2 := by eval_meander
example : closedMod4Formula 34 = 0 := by eval_meander
example : closedMod4Formula 35 = 2 := by eval_meander
example : closedMod4Formula 36 = 0 := by eval_meander
example : closedMod4Formula 37 = 0 := by eval_meander
example : closedMod4Formula 38 = 0 := by eval_meander
example : closedMod4Formula 39 = 0 := by eval_meander
example : closedMod4Formula 40 = 0 := by eval_meander
example : closedMod4Formula 41 = 0 := by eval_meander
example : closedMod4Formula 42 = 0 := by eval_meander
example : closedMod4Formula 117 = 0 := by eval_meander
example : closedMod4Formula 119 = 0 := by eval_meander
example : closedMod4Formula 121 = 2 := by eval_meander
example : closedMod4Formula 123 = 2 := by eval_meander
example : closedMod4Formula 125 = 2 := by eval_meander
example : closedMod4Formula 127 = 0 := by eval_meander
example : closedMod4Formula 129 = 2 := by eval_meander
example : closedMod4Formula 131 = 2 := by eval_meander
example : closedMod4Formula 133 = 0 := by eval_meander

-- Formula evaluation checks for Semi(N) mod 4 (1..7, 117..133)
example : semiMod4Formula 0 = 0 := by eval_meander
example : semiMod4Formula 1 = 1 := by eval_meander
example : semiMod4Formula 2 = 1 := by eval_meander
example : semiMod4Formula 3 = 2 := by eval_meander
example : semiMod4Formula 4 = 0 := by eval_meander
example : semiMod4Formula 5 = 2 := by eval_meander
example : semiMod4Formula 6 = 0 := by eval_meander
example : semiMod4Formula 7 = 2 := by eval_meander
example : semiMod4Formula 117 = 2 := by eval_meander
example : semiMod4Formula 119 = 0 := by eval_meander
example : semiMod4Formula 121 = 0 := by eval_meander
example : semiMod4Formula 123 = 2 := by eval_meander
example : semiMod4Formula 125 = 2 := by eval_meander
example : semiMod4Formula 127 = 2 := by eval_meander
example : semiMod4Formula 129 = 0 := by eval_meander
example : semiMod4Formula 131 = 2 := by eval_meander
example : semiMod4Formula 133 = 2 := by eval_meander

-- Exact small counts Open(1..4) and formula evaluation checks for Open(N) mod 4
example : openMeanderCount 1 = 1 := openMeanderCount_one
example : openMeanderCount 2 = 1 := openMeanderCount_two
example : openMeanderCount 3 = 2 := openMeanderCount_three
example : openMeanderCount 4 = 3 := openMeanderCount_four
example : openMod4Formula 0 = 0 := by eval_meander
example : openMod4Formula 1 = 1 := by eval_meander
example : openMod4Formula 2 = 1 := by eval_meander
example : openMod4Formula 3 = 2 := by eval_meander
example : openMod4Formula 4 = 3 := by eval_meander
example : openMod4Formula 5 = 0 := by eval_meander
example : openMod4Formula 6 = 2 := by eval_meander
example : openMod4Formula 7 = 2 := by eval_meander
example : openMod4Formula 8 = 1 := by eval_meander
example : openMod4Formula 9 = 2 := by eval_meander
example : openMod4Formula 10 = 2 := by eval_meander
example : openMod4Formula 11 = 0 := by eval_meander
example : openMod4Formula 12 = 2 := by eval_meander
example : openMod4Formula 13 = 0 := by eval_meander
example : openMod4Formula 14 = 2 := by eval_meander
example : openMod4Formula 15 = 2 := by eval_meander
example : openMod4Formula 16 = 3 := by eval_meander
example : openMod4Formula 17 = 2 := by eval_meander
example : openMod4Formula 18 = 2 := by eval_meander
example : openMod4Formula 19 = 0 := by eval_meander
example : openMod4Formula 20 = 2 := by eval_meander
example : openMod4Formula 42 = 0 := by eval_meander
example : openMod4Formula 64 = 3 := by eval_meander
example : openMod4Formula 68 = 2 := by eval_meander
example : openMod4Formula 72 = 2 := by eval_meander
example : openMod4Formula 76 = 0 := by eval_meander
example : openMod4Formula 80 = 2 := by eval_meander
example : openMod4Formula 84 = 0 := by eval_meander

-- Exact axiom snapshots for all main public theorems

/-- info: 'ModuloFourMeanders.closedMeanderCount_even_mod_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ModuloFourMeanders.closedMeanderCount_even_mod_four

/-- info: 'ModuloFourMeanders.closedMeanderCount_odd_bridge_mod_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ModuloFourMeanders.closedMeanderCount_odd_bridge_mod_four

/-- info: 'ModuloFourMeanders.semiMeanderCount_even_rec_mod_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ModuloFourMeanders.semiMeanderCount_even_rec_mod_four

/-- info: 'ModuloFourMeanders.normDisk_succ_card_eq_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ModuloFourMeanders.normDisk_succ_card_eq_two

/-- info: 'ModuloFourMeanders.markedDiagram_card_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ModuloFourMeanders.markedDiagram_card_even

/-- info: 'ModuloFourMeanders.odd_meander_shift_congruence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ModuloFourMeanders.odd_meander_shift_congruence

/-- info: 'ModuloFourMeanders.closedMeanderCount_mod_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ModuloFourMeanders.closedMeanderCount_mod_four

/-- info: 'ModuloFourMeanders.semiMeanderCount_mod_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ModuloFourMeanders.semiMeanderCount_mod_four

/--
info: 'ModuloFourMeanders.unorderedClosedMeanderCount_pow_two_mul_mod_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ModuloFourMeanders.unorderedClosedMeanderCount_pow_two_mul_mod_four

/--
info: 'ModuloFourMeanders.half_succ_mul_closedMeanderCount_mod_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ModuloFourMeanders.half_succ_mul_closedMeanderCount_mod_four

/-- info: 'ModuloFourMeanders.semiOddSeries_quartic_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ModuloFourMeanders.semiOddSeries_quartic_eq_zero

/-- info: 'ModuloFourMeanders.semiQuarticPoly_eval_semiOddSeries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ModuloFourMeanders.semiQuarticPoly_eval_semiOddSeries

/-- info: 'ModuloFourMeanders.closedQuarticPoly_eval_closedOddSeries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ModuloFourMeanders.closedQuarticPoly_eval_closedOddSeries

/-- info: 'ModuloFourMeanders.semiQuarticPoly_irreducible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ModuloFourMeanders.semiQuarticPoly_irreducible

/-- info: 'ModuloFourMeanders.semiQuarticPoly_irreducible_ratFunc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ModuloFourMeanders.semiQuarticPoly_irreducible_ratFunc

/-- info: 'ModuloFourMeanders.closedQuarticPoly_irreducible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ModuloFourMeanders.closedQuarticPoly_irreducible

/-- info: 'ModuloFourMeanders.closedQuarticPoly_irreducible_ratFunc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ModuloFourMeanders.closedQuarticPoly_irreducible_ratFunc

/-- info: 'ModuloFourMeanders.semiOddSeries_unique_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ModuloFourMeanders.semiOddSeries_unique_root

/-- info: 'ModuloFourMeanders.closedMod4_twoKernel_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ModuloFourMeanders.closedMod4_twoKernel_card

/-- info: 'ModuloFourMeanders.semiMod4_twoKernel_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ModuloFourMeanders.semiMod4_twoKernel_card

/-- info: 'ModuloFourMeanders.closedMod4_support_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ModuloFourMeanders.closedMod4_support_card_le

/-- info: 'ModuloFourMeanders.semiMod4_support_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ModuloFourMeanders.semiMod4_support_card_le

/-- info: 'ModuloFourMeanders.closedMod4_density_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ModuloFourMeanders.closedMod4_density_zero

/-- info: 'ModuloFourMeanders.semiMod4_density_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ModuloFourMeanders.semiMod4_density_zero

/-- info: 'ModuloFourMeanders.openMeanderCount_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ModuloFourMeanders.openMeanderCount_odd

/-- info: 'ModuloFourMeanders.openMeanderCount_mod_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ModuloFourMeanders.openMeanderCount_mod_two

/--
info: 'ModuloFourMeanders.openMeanderCount_two_mul_odd_mod_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ModuloFourMeanders.openMeanderCount_two_mul_odd_mod_four

/--
info: 'ModuloFourMeanders.openMeanderCount_four_mul_mod_four_reduction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ModuloFourMeanders.openMeanderCount_four_mul_mod_four_reduction

/-- info: 'ModuloFourMeanders.openExteriorWeight_mod_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ModuloFourMeanders.openExteriorWeight_mod_four

/-- info: 'ModuloFourMeanders.openMeanderCount_four_mul_mod_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ModuloFourMeanders.openMeanderCount_four_mul_mod_four

/-- info: 'ModuloFourMeanders.openMeanderCount_mod_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ModuloFourMeanders.openMeanderCount_mod_four

/--
info: 'ModuloFourMeanders.openOddHighQuarticPoly_irreducible_ratFunc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ModuloFourMeanders.openOddHighQuarticPoly_irreducible_ratFunc

/--
info: 'ModuloFourMeanders.openHighOcticPoly_eval_openHighSeries' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ModuloFourMeanders.openHighOcticPoly_eval_openHighSeries

/-- info: 'ModuloFourMeanders.openHighOcticPoly_irreducible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ModuloFourMeanders.openHighOcticPoly_irreducible

/-- info: 'ModuloFourMeanders.openHighOcticPoly_irreducible_ratFunc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ModuloFourMeanders.openHighOcticPoly_irreducible_ratFunc

/-- info: 'ModuloFourMeanders.openMod4_twoKernel_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ModuloFourMeanders.openMod4_twoKernel_card

/-- info: 'ModuloFourMeanders.openHighBit_twoKernel_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ModuloFourMeanders.openHighBit_twoKernel_card

/-- info: 'ModuloFourMeanders.openLowBit_twoKernel_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ModuloFourMeanders.openLowBit_twoKernel_card

/-- info: 'ModuloFourMeanders.openOddHigh_twoKernel_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ModuloFourMeanders.openOddHigh_twoKernel_card

/-- info: 'ModuloFourMeanders.openEvenHigh_twoKernel_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ModuloFourMeanders.openEvenHigh_twoKernel_card

/-- info: 'ModuloFourMeanders.openMod4_support_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ModuloFourMeanders.openMod4_support_card_le

/-- info: 'ModuloFourMeanders.openMod4_support_card_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ModuloFourMeanders.openMod4_support_card_ge

/-- info: 'ModuloFourMeanders.openMod4_density_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ModuloFourMeanders.openMod4_density_zero
