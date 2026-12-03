import ModuloFourMeanders.Mod4.OpenReduction
import ModuloFourMeanders.Mod4.ClosedForms

/-! # Exterior weight and marked gaps

Gap `j` lies immediately before site `j`. Its height counts the arches with one
endpoint on either side. Cutting one exterior arch removes precisely that arch
from every gap it crosses.
-/

namespace ModuloFourMeanders

/-- Choose one proper return on each page. -/
def openUpperReturnPairCount (h : ℕ) : ℕ :=
  ∑ x : ClosedMeander h, (x.1.1.exteriorArchCount - 1) * (x.1.2.exteriorArchCount - 1)

/-- Choose an unordered pair of distinct proper returns on the lower page. -/
def openTwoLowerReturnsCount (h : ℕ) : ℕ :=
  ∑ x : ClosedMeander h, (x.1.2.exteriorArchCount - 1).choose 2

private def crossing {N : ℕ} (f : Fin N → Fin N) (j : Fin N) :=
  Finset.univ.filter fun a ↦ a < j ∧ j ≤ f a

/-- Choose a gap crossed by exactly one lower arch. -/
def openHeightOneGapCount (h : ℕ) : ℕ :=
  ∑ x : ClosedMeander h, (Finset.univ.filter fun j ↦ (crossing x.1.2 j).card = 1).card

/-- Mark an exterior arch of the variable page of a semi-meander. -/
def markedSemiMeanderCount (h : ℕ) : ℕ :=
  if h = 0 then 0 else ∑ P : SemiMeander h, P.1.exteriorArchCount

private abbrev Mark {h : ℕ} (P : NCMatching h) :=
  { p : Fin (2 * h) // P.isExteriorArch p (P p) }

private theorem mark_card {h : ℕ} (P : NCMatching h) :
    Fintype.card (Mark P) = P.exteriorArchCount := by
  simp [NCMatching.exteriorArchCount, Fintype.card_subtype]

private theorem gap_empty {N : ℕ} (P : NCPartialMatching N) (j : Fin N) :
    crossing P j = ∅ ↔ P.isExteriorArch j (P j) ∨ P j = j := by
  have eqn : crossing P j = ∅ ↔ ∀ a, a < j → P a < j := by
    simp [crossing, Finset.filter_eq_empty_iff]
  rw [eqn]
  constructor
  · intro ret
    rcases lt_trichotomy j (P j) with lt | eq | gt
    · exact .inl ⟨lt, rfl, fun a ha ↦ (lt.trans' (ret a ha)).not_gt⟩
    · exact .inr eq.symm
    · have bad := ret (P j) gt
      rw [P.involutive] at bad
      exact False.elim (lt_irrefl _ bad)
  · intro hj a ha
    by_contra! hjp
    rcases hj with ext | fix
    · rcases hjp.eq_or_lt with eq | gt
      · have := P.involutive a
        rw [← eq] at this
        exact (ha.trans ext.1).ne this.symm
      · rcases lt_trichotomy (P a) (P j) with lt | eq | gt'
        · exact P.noncrossing _ _ _ _ ha gt lt rfl rfl
        · exact ha.ne (P.involutive.injective eq)
        · exact ext.2.2 a ha gt'
    · rcases hjp.eq_or_lt with eq | gt
      · exact ha.ne ((P.involutive.injective (eq.symm.trans fix.symm)))
      · exact P.exposed_fixed a j ha gt fix

private theorem empty_gap_count {N : ℕ} (P : NCPartialMatching N) :
    (∑ j, if crossing P j = ∅ then 1 else 0) = P.exteriorArchCount + P.defectCount := by
  have term (j : Fin N) : (if crossing P j = ∅ then 1 else 0) =
      (if P.isExteriorArch j (P j) then 1 else 0) + (if P j = j then 1 else 0) := by
    simp only [gap_empty]
    by_cases he : P.isExteriorArch j (P j)
    · simp [he, he.1.ne']
    · simp [he]
  simp [term, Finset.sum_add_distrib, NCPartialMatching.exteriorArchCount,
    NCPartialMatching.defectCount]

private def full {h : ℕ} (P : NCMatching h) : NCPartialMatching (2 * h) :=
  ⟨P, P.involutive, P.noncrossing, fun _ _ _ _ ↦ P.no_fixed _⟩

private theorem full_count {h : ℕ} (P : NCMatching h) :
    (∑ j, if crossing P j = ∅ then 1 else 0) = P.exteriorArchCount := by
  have e := empty_gap_count (full P)
  change (∑ j, if crossing P j = ∅ then 1 else 0) = _ at e
  simpa [full, NCPartialMatching.defectCount, P.no_fixed,
    NCMatching.exteriorArchCount, NCPartialMatching.exteriorArchCount,
    NCMatching.isExteriorArch, NCPartialMatching.isExteriorArch] using e

private theorem exterior_pos {h : ℕ} (hh : 1 ≤ h) (P : NCMatching h) :
    0 < P.exteriorArchCount := by
  let z : Fin (2 * h) := ⟨0, by omega⟩
  apply Finset.card_pos.mpr
  refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  refine ⟨lt_of_le_of_ne (show z ≤ P z from Nat.zero_le _) (P.no_fixed z).symm, rfl, ?_⟩
  intro a ha
  exact False.elim ((show z ≤ a from Nat.zero_le _).not_gt ha)

private noncomputable def cutOpen {h : ℕ} (hh : 1 ≤ h) (x : ClosedMeander h) (p : Mark x.1.2) :=
  (openMeanderEvenEquivMarkedClosed h hh).symm ⟨(x, p.1), p.2⟩

private theorem cut_fun {h : ℕ} (hh : 1 ≤ h) (x : ClosedMeander h) (p : Mark x.1.2)
    (a : Fin (2 * h)) : (cutOpen hh x p).1.2 a =
      if a = p.1 ∨ a = x.1.2 p.1 then a else x.1.2 a := by
  cases h with
  | zero => omega
  | succ h => rfl

private theorem cut_upper {h : ℕ} (hh : 1 ≤ h) (x : ClosedMeander h) (p : Mark x.1.2) :
    (cutOpen hh x p).1.1.exteriorArchCount = x.1.1.exteriorArchCount := by
  cases h with
  | zero => omega
  | succ h => rfl

private theorem cut_crossing {h : ℕ} (hh : 1 ≤ h) (x : ClosedMeander h) (p : Mark x.1.2)
    (j : Fin (2 * h)) :
    crossing (cutOpen hh x p).1.2 j = (crossing x.1.2 j).erase p.1 := by
  ext a
  simp only [crossing, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, cut_fun]
  split_ifs with eq
  · rcases eq with rfl | rfl
    · simp
    · rw [x.1.2.involutive]
      have lt := p.2.1
      grind [le_antisymm]
  · tauto

private theorem unique_crossing_mark {h : ℕ} (P : NCMatching h) (j a : Fin (2 * h))
    (eq : crossing P j = {a}) : P.isExteriorArch a (P a) := by
  have mem : a ∈ crossing P j := eq ▸ Finset.mem_singleton_self a
  obtain ⟨lt, le⟩ := (Finset.mem_filter.mp mem).2
  refine ⟨lt.trans_le le, rfl, ?_⟩
  intro b hb hba
  have hb' : b ∈ crossing P j := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hb.trans lt, le.trans hba.le⟩
  exact hb.ne (Finset.mem_singleton.mp (eq ▸ hb'))

private theorem cuts_at_gap {h : ℕ} (hh : 1 ≤ h) (x : ClosedMeander h) (j : Fin (2 * h)) :
    (∑ p : Mark x.1.2, if crossing (cutOpen hh x p).1.2 j = ∅ then 1 else 0) =
      (if crossing x.1.2 j = ∅ then x.1.2.exteriorArchCount else 0) +
      (if (crossing x.1.2 j).card = 1 then 1 else 0) := by
  simp only [cut_crossing]
  let s := crossing x.1.2 j
  change (∑ p : Mark x.1.2, if s.erase p.1 = ∅ then 1 else 0) = _
  by_cases empty : s = ∅
  · simp [← show s = crossing x.1.2 j from rfl, empty, mark_card]
  by_cases one : s.card = 1
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp one
    let p : Mark x.1.2 := ⟨a, unique_crossing_mark _ _ _ ha⟩
    have del (q : Mark x.1.2) : s.erase q.1 = ∅ ↔ q = p := by
      by_cases same : q = p
      · subst q; simp [ha, p]
      · have neq : a ≠ q.1 := fun e ↦ same (Subtype.ext e.symm)
        simp [ha, Finset.erase_eq_of_notMem, neq.symm, same]
    simp [← show s = crossing x.1.2 j from rfl, empty, one, del]
  · have keep (p : Mark x.1.2) : s.erase p.1 ≠ ∅ := by
      intro e
      have card := Finset.card_erase_add_one (s := s) (a := p.1)
      by_cases mem : p.1 ∈ s
      · exact one (by simpa [e] using (card mem).symm)
      · exact empty ((Finset.erase_eq_of_notMem mem).symm.trans e)
    simp [← show s = crossing x.1.2 j from rfl, empty, one, keep]

private theorem lower_cuts {h : ℕ} (hh : 1 ≤ h) (x : ClosedMeander h) :
    (∑ p : Mark x.1.2, (cutOpen hh x p).1.2.exteriorArchCount) + 2 * x.1.2.exteriorArchCount =
      x.1.2.exteriorArchCount ^ 2 +
      (Finset.univ.filter fun j ↦ (crossing x.1.2 j).card = 1).card := by
  let d := x.1.2.exteriorArchCount
  have lc (p : Mark x.1.2) := empty_gap_count (cutOpen hh x p).1.2
  have df (p : Mark x.1.2) : (cutOpen hh x p).1.2.defectCount = 2 := by
    simpa using (cutOpen hh x p).2.2.1
  have lhs := fun p : Mark x.1.2 ↦ (lc p).trans (by rw [df p])
  have sum := congrArg (fun f : Mark x.1.2 → ℕ ↦ ∑ p, f p) (funext lhs)
  rw [Finset.sum_comm] at sum
  simp only [cuts_at_gap hh, Finset.sum_add_distrib] at sum
  have mult (j : Fin (2 * h)) :
      (if crossing x.1.2 j = ∅ then x.1.2.exteriorArchCount else 0) =
      (if crossing x.1.2 j = ∅ then 1 else 0) * d := by split <;> simp [d]
  simp only [mult, ← Finset.sum_mul, full_count, Finset.sum_const, Finset.card_univ,
    mark_card, nsmul_eq_mul] at sum
  simpa [pow_two, d, Nat.mul_comm] using sum.symm

private theorem twice_choose (n : ℕ) : 2 * n.choose 2 + n = n * n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    grind

private def markSigma (h : ℕ) : MarkedClosedMeander h ≃ (x : ClosedMeander h) × Mark x.1.2 :=
  ⟨fun p ↦ ⟨p.1.1, p.1.2, p.2⟩, fun p ↦ ⟨(p.1, p.2.1), p.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Opening each exterior arch and counting empty gaps gives the exact weight identity. -/
theorem openExteriorWeight_decomposition (h : ℕ) (hh : 1 ≤ h) :
    openExteriorWeight h + 3 * closedMeanderCount h = 3 * openMeanderCount (2 * h) +
      openUpperReturnPairCount h + 2 * openTwoLowerReturnsCount h + openHeightOneGapCount h := by
  let w (x : OpenMeander (2 * h)) := x.1.1.exteriorArchCount + x.1.2.exteriorArchCount
  have wt : openExteriorWeight h = ∑ x : ClosedMeander h, ∑ p : Mark x.1.2, w (cutOpen hh x p) := by
    let e := (markSigma h).symm.trans (openMeanderEvenEquivMarkedClosed h hh).symm
    have eqn := e.sum_comp w
    rw [Fintype.sum_sigma] at eqn
    simp only [openExteriorWeight, show h ≠ 0 by omega, ↓reduceIte]
    apply eqn.symm.trans
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro p _
    rfl
  have point (x : ClosedMeander h) : (∑ p : Mark x.1.2, w (cutOpen hh x p)) + 3 =
      x.1.1.exteriorArchCount + 2 * x.1.2.exteriorArchCount +
      (x.1.1.exteriorArchCount - 1) * (x.1.2.exteriorArchCount - 1) +
      2 * (x.1.2.exteriorArchCount - 1).choose 2 +
      (Finset.univ.filter fun j ↦ (crossing x.1.2 j).card = 1).card := by
    have lower := lower_cuts hh x
    have binom := twice_choose (x.1.2.exteriorArchCount - 1)
    simp only [w, cut_upper, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      mark_card, nsmul_eq_mul]
    obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero (exterior_pos hh x.1.1).ne'
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (exterior_pos hh x.1.2).ne'
    rw [hd] at lower binom
    rw [hu, hd]
    simp only [Nat.add_one_sub_one] at binom ⊢
    grind
  have total := congrArg (fun f : ClosedMeander h → ℕ ↦ ∑ x, f x) (funext point)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, ← wt] at total
  have swap := Equiv.sum_comp (pageSwap h) (fun x : ClosedMeander h ↦ x.1.2.exteriorArchCount)
  change (∑ x : ClosedMeander h, x.1.1.exteriorArchCount) = _ at swap
  simp only [swap, ← openMeanderCount_even_eq_sum h hh] at total
  simp only [closedMeanderCount, show h ≠ 0 by omega, ↓reduceIte, openTwoLowerReturnsCount,
    openUpperReturnPairCount, openHeightOneGapCount]
  simp only [Nat.cast_id] at total
  omega

/-! ## One proper return on each page

Page exchange acts freely above order one. A reflection-fixed pair of marks would put
both marks at the middle gap, where a common return disconnects the overlay.
-/

private def Return {N : ℕ} (P : Fin N → Fin N) (j : ℕ) := ∀ i, i.val < j ↔ (P i).val < j

private instance {N : ℕ} (P : Fin N → Fin N) (j : ℕ) : Decidable (Return P j) :=
  inferInstanceAs (Decidable (∀ _, _ ↔ _))

private theorem return_empty {h : ℕ} (P : NCMatching h) (j : Fin (2 * h)) :
    Return P j.val ↔ crossing P j = ∅ := by
  simp only [crossing, Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies,
    not_and, not_le]
  exact ⟨fun ret i ↦ (ret i).mp, fun ret i ↦
    ⟨fun lt ↦ ret lt, fun lt ↦ by
      have e := @ret (P i) lt
      rw [P.involutive] at e
      exact e⟩⟩

private abbrev Gap {h : ℕ} (P : NCMatching h) :=
  { j : Fin (2 * h) // 0 < j.val ∧ Return P j.val }

private theorem gap_card {h : ℕ} (hh : 1 ≤ h) (P : NCMatching h) :
    Fintype.card (Gap P) + 1 = P.exteriorArchCount := by
  let z : Fin (2 * h) := ⟨0, by omega⟩
  have term (j : Fin (2 * h)) : (if crossing P j = ∅ then 1 else 0) =
      (if 0 < j.val ∧ Return P j.val then 1 else 0) + (if j = z then 1 else 0) := by
    by_cases eq : j = z
    · subst j; simp [z, crossing, Fin.lt_def]
    · have pos : 0 < j.val := Nat.pos_of_ne_zero (fun he ↦ eq (Fin.ext he))
      simp [pos, eq, return_empty]
  have eq := full_count P
  simp only [term, Finset.sum_add_distrib] at eq
  simpa [Fintype.card_subtype] using eq

private def flipGap {N : ℕ} (j : Fin N) (hj : 0 < j.val) : Fin N := ⟨N - j.val, by omega⟩

private theorem reverse_return {h : ℕ} (P : NCMatching h) {j : Fin (2 * h)}
    (ret : Return P j.val) : Return (actReflEdge h P) (2 * h - j.val) := by
  intro i
  have r := not_congr (ret i.rev)
  change i.val < 2 * h - j.val ↔ (P i.rev).rev.val < 2 * h - j.val
  simp only [Fin.val_rev] at r ⊢
  have a := i.isLt
  have b := (P i.rev).isLt
  have c := j.isLt
  omega

private abbrev GapPair (h : ℕ) :=
  { x : ClosedMeander h × Fin (2 * h) × Fin (2 * h) //
    (0 < x.2.1.val ∧ Return x.1.1.1 x.2.1.val) ∧ (0 < x.2.2.val ∧ Return x.1.1.2 x.2.2.val) }

private def gapPairSigma (h : ℕ) :
    GapPair h ≃ (x : ClosedMeander h) × Gap x.1.1 × Gap x.1.2 where
  toFun x := ⟨x.1.1, ⟨x.1.2.1, x.2.1⟩, ⟨x.1.2.2, x.2.2⟩⟩
  invFun x := ⟨(x.1, x.2.1.1, x.2.2.1), x.2.1.2, x.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem gapPair_card (h : ℕ) (hh : 1 ≤ h) :
    Fintype.card (GapPair h) = openUpperReturnPairCount h := by
  rw [Fintype.card_congr (gapPairSigma h), Fintype.card_sigma]
  have card (P : NCMatching h) : Fintype.card (Gap P) = P.exteriorArchCount - 1 := by
    have := gap_card hh P
    omega
  simp [openUpperReturnPairCount, Fintype.card_prod, card]

private def swapPair {h : ℕ} (x : GapPair h) : GapPair h :=
  ⟨(pageSwap h x.1.1, x.1.2.2, x.1.2.1), x.2.2, x.2.1⟩

private def reversePair {h : ℕ} (x : GapPair h) : GapPair h :=
  ⟨(ClosedMeander.actReflEdge h x.1.1, flipGap _ x.2.1.1, flipGap _ x.2.2.1),
    ⟨Nat.sub_pos_of_lt x.1.2.1.isLt, reverse_return _ x.2.1.2⟩,
    ⟨Nat.sub_pos_of_lt x.1.2.2.isLt, reverse_return _ x.2.2.2⟩⟩

private theorem mirror_twice {h : ℕ} (P : NCMatching h) :
    actReflEdge h (actReflEdge h P) = P := by
  apply NCMatching.ext
  funext i
  change (P i.rev.rev).rev.rev = P i
  simp

private theorem reverse_pair_twice {h : ℕ} : Function.Involutive (@reversePair h) := by
  intro x
  apply Subtype.ext
  refine Prod.ext (Subtype.ext (Prod.ext (mirror_twice _) (mirror_twice _))) (Prod.ext ?_ ?_)
  all_goals apply Fin.ext; dsimp [reversePair, flipGap]; omega

private theorem reverse_pair_free {h : ℕ} (x : GapPair h) : reversePair x ≠ x := by
  intro eq
  let j := x.1.2.1
  let k := x.1.2.2
  have a : 2 * h - j.val = j.val := congrArg (fun y : GapPair h ↦ y.1.2.1.val) eq
  have b : 2 * h - k.val = k.val := congrArg (fun y : GapPair h ↦ y.1.2.2.val) eq
  have jk : j = k := Fin.ext (by have := j.isLt; have := k.isLt; omega)
  let z : Fin (2 * h) := ⟨0, by have := j.isLt; omega⟩
  have lower : Return x.1.1.1.2 j.val := jk ▸ x.2.2.2
  have inside (y : Fin (2 * h)) (path : OverlayPath x.1.1.1.1.toFun x.1.1.1.2.toFun z y) :
      y.val < j.val := by
    induction path with
    | refl => exact x.2.1.1
    | tail _ step ih =>
      rcases step with rfl | rfl
      · exact (x.2.1.2 _).mp ih
      · exact (lower _).mp ih
  exact lt_irrefl _ (inside j (x.1.1.2 z j))

private abbrev reverSwap {h : ℕ} (x : GapPair h) := swapPair (reversePair x)

private theorem gap_orbit {h : ℕ} (hh : 2 ≤ h) :
    openUpperReturnPairCount h ≡ Fintype.card { x : GapPair h // reverSwap x = x } [MOD 4] := by
  rw [← gapPair_card h (by omega)]
  have s := card_mod_four_of_commuting_involutions (@swapPair h) reversePair
    (fun _ ↦ rfl) reverse_pair_twice (fun _ ↦ rfl)
    (fun x hx ↦ pageSwap_no_fixed hh _ (congrArg (fun y : GapPair h ↦ y.1.1) hx))
  have empty : Fintype.card { x : GapPair h // reversePair x = x } = 0 :=
    Fintype.card_eq_zero_iff.mpr ⟨fun x ↦ reverse_pair_free x.1 x.2⟩
  simpa only [empty, zero_add] using s

/-- At even order, reflection followed by page exchange cannot fix a connected pair. -/
theorem openUpperReturnPairCount_even_mod_four (h : ℕ) (hh : 2 ≤ h) (hev : h % 2 = 0) :
    openUpperReturnPairCount h ≡ 0 [MOD 4] := by
  apply (gap_orbit hh).trans
  apply congrArg (· % 4)
  apply Fintype.card_eq_zero_iff.mpr
  refine ⟨fun ⟨x, hx⟩ ↦ ?_⟩
  let P := x.1.1.1.1
  have mir : actReflEdge h P = x.1.1.1.2 := congrArg (fun y : GapPair h ↦ y.1.1.1.2) hx
  have color : blackFaceCount P = blackFaceCount (actReflEdge h P) :=
    Fintype.card_congr ((faceActReflEdge P).subtypeEquiv (fun f ↦ by simp))
  have opposite := blackFaceCount_snd_eq_whiteFaceCount_fst (by omega : 1 ≤ h) x.1.1
  have total := blackFaceCount_add_whiteFaceCount (by omega : 1 ≤ h) P
  rw [mir] at color
  change _ = whiteFaceCount P at opposite
  omega

private theorem rainbow_connected {h : ℕ} (ho : h % 2 = 1) (P : NCMatching h) :
    IsOverlayConnected P (actReflEdge h P) ↔ IsOverlayConnected P (rainbow h) := by
  let s := (rainbow h).toFun
  have hs : Function.Involutive s := (rainbow h).involutive
  change IsOverlayConnected P (s ∘ P ∘ s) ↔ IsOverlayConnected P s
  classical
  let q := s ∘ P ∘ s
  have hq : Function.Involutive q := fun i ↦ by simp [q, hs _, P.involutive _]
  constructor
  · intro conn x y
    induction conn x y with
    | refl => exact .refl
    | tail _ step ih =>
      rcases step with rfl | rfl
      · exact ih.tail (.inl rfl)
      · exact ((ih.tail (.inr rfl)).tail (.inl rfl)).tail (.inr rfl)
  intro conn
  let z : Fin (2 * h) := ⟨0, by omega⟩
  let c := OverlayPath P.toFun q z
  have reflect {x y} (w : OverlayPath P.toFun q x y) : OverlayPath P.toFun q (s x) (s y) := by
    induction w with
    | refl => exact .refl
    | tail _ step ih =>
      rcases step with rfl | rfl
      · exact ih.tail (.inr (by simp [q, hs _]))
      · exact ih.tail (.inl (hs _))
  have cover (x) : c x ∨ c (s x) := by
    induction conn z x with
    | refl => exact .inl .refl
    | tail _ step ih =>
      rcases step with rfl | rfl
      · exact ih.imp (fun a ↦ a.tail (.inl rfl)) (fun a ↦ a.tail (.inr (by simp [q, hs _])))
      · simpa only [hs _] using ih.symm
  by_cases same : c (s z)
  · have all (x) : c x := (cover x).elim id fun e ↦
      same.trans (by simpa only [hs _] using reflect e)
    exact fun x y ↦ (OverlayPath.reverse P.involutive hq (all x)).trans (all y)
  have flip (x) : c (s x) ↔ ¬ c x := by
    constructor
    · intro a b
      exact same (a.trans (OverlayPath.reverse P.involutive hq (reflect b)))
    · exact (cover x).resolve_left
  let e : { x // ¬ c x } ≃ { x // c x } :=
    ⟨fun x ↦ ⟨s x.1, (flip _).mpr x.2⟩, fun x ↦ ⟨s x.1, fun hx ↦ (flip _).mp hx x.2⟩,
      fun x ↦ Subtype.ext (hs _), fun x ↦ Subtype.ext (hs _)⟩
  have double := Fintype.card_congr (Equiv.sumCompl c)
  rw [Fintype.card_sum, Fintype.card_congr e] at double
  have even := card_mod_two_of_free_involution (α := { x // c x })
    (fun x ↦ ⟨P x.1, x.2.tail (.inl rfl)⟩) (fun x ↦ Subtype.ext (P.involutive _))
    (fun x hx ↦ P.no_fixed _ (congrArg Subtype.val hx))
  rw [Fintype.card_fin] at double
  omega

private abbrev SemiGap (h : ℕ) := (P : SemiMeander h) × Gap P.1

private def semiGapToPair {h : ℕ} (ho : h % 2 = 1) (p : SemiGap h) : GapPair h :=
  ⟨(⟨(p.1.1, actReflEdge h p.1.1), (rainbow_connected ho _).mpr p.1.2⟩,
    p.2.1, flipGap _ p.2.2.1), p.2.2, Nat.sub_pos_of_lt p.2.1.isLt, reverse_return _ p.2.2.2⟩

private def semiGapEquiv (h : ℕ) (ho : h % 2 = 1) :
    { x : GapPair h // reverSwap x = x } ≃ SemiGap h where
  toFun x := by
    let y := x.1
    have second : actReflEdge h y.1.1.1.1 = y.1.1.1.2 :=
      congrArg (fun z : GapPair h ↦ z.1.1.1.2) x.2
    exact ⟨⟨y.1.1.1.1, (rainbow_connected ho _).mp (second ▸ y.1.1.2)⟩, y.1.2.1, y.2.1⟩
  invFun p := ⟨semiGapToPair ho p, by
    apply Subtype.ext
    refine Prod.ext (Subtype.ext (Prod.ext (mirror_twice _) rfl)) (Prod.ext ?_ rfl)
    apply Fin.ext
    change 2 * h - (2 * h - p.2.1.val) = p.2.1.val
    have := p.2.1.isLt
    omega⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext (Subtype.ext (Prod.ext rfl ?_)) (Prod.ext rfl ?_)
    · exact (congrArg (fun z : GapPair h ↦ z.1.1.1.2) x.2 :)
    · exact (congrArg (fun z : GapPair h ↦ z.1.2.2) x.2 :)
  right_inv _ := rfl

/-- At odd order the surviving fixed pairs correspond to proper returns on rainbow diagrams. -/
theorem openUpperReturnPairCount_odd_mod_four (h : ℕ) (hh : 3 ≤ h) (hodd : h % 2 = 1) :
    openUpperReturnPairCount h + semiMeanderCount h ≡ markedSemiMeanderCount h [MOD 4] := by
  have eq := (gap_orbit (by omega : 2 ≤ h)).add_right (semiMeanderCount h)
  rw [Fintype.card_congr (semiGapEquiv h hodd), Fintype.card_sigma] at eq
  have card (P : SemiMeander h) := gap_card (by omega : 1 ≤ h) P.1
  have total := congrArg (fun f : SemiMeander h → ℕ ↦ ∑ P, f P) (funext card)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_one] at total
  simp only [semiMeanderCount, markedSemiMeanderCount, show h ≠ 0 by omega, ↓reduceIte] at eq ⊢
  exact total ▸ eq

private theorem semi_mirror_free {n : ℕ} (hn : 3 ≤ n) (P : SemiMeander n) :
    actReflEdge n P.1 ≠ P.1 := by
  intro he
  let p := P.1.toFun
  let s := (rainbow n).toFun
  have hp : Function.Involutive p := P.1.involutive
  have hs : Function.Involutive s := (rainbow n).involutive
  have comm (i) : s (p i) = p (s i) := by
    have h := congrArg (fun Q : NCMatching n ↦ Q (s i)) he
    change s (p (s (s i))) = _ at h
    rwa [hs] at h
  let z : Fin (2 * n) := ⟨0, by omega⟩
  let orbit : Finset (Fin (2 * n)) := {z, p z, s z, s (p z)}
  have all (y) : y ∈ orbit := by
    induction P.2 z y with
    | refl => simp [orbit]
    | @tail x y _ step ih =>
      change y = p x ∨ y = s x at step
      simp only [orbit, Finset.mem_insert, Finset.mem_singleton] at ih ⊢
      rcases ih with rfl | rfl | rfl | rfl <;> rcases step with rfl | rfl <;>
        simp [← comm, hp _, hs _]
  have eqn : Finset.univ = orbit := Finset.eq_of_subset_of_card_le (fun x _ ↦ all x)
    (Finset.card_le_univ _)
  have bound : orbit.card ≤ 4 := calc
    _ ≤ ({p z, s z, s (p z)} : Finset _).card + 1 := Finset.card_insert_le _ _
    _ ≤ (({s z, s (p z)} : Finset _).card + 1) + 1 := by gcongr; apply Finset.card_insert_le
    _ ≤ ((({s (p z)} : Finset _).card + 1) + 1) + 1 := by gcongr; apply Finset.card_insert_le
    _ = 4 := by simp
  rw [← eqn, Finset.card_univ, Fintype.card_fin] at bound
  omega

private abbrev SemiMarked (h : ℕ) :=
  { x : SemiMeander h × Fin (2 * h) // x.1.1.isExteriorArch x.2 (x.1.1 x.2) }

private def reverseSemiMark {h : ℕ} (x : SemiMarked h) : SemiMarked h := by
  let P := x.1.1.1
  let p := x.1.2
  have conn := (isOverlayConnected_conj (reflEdgePerm h) P (rainbow h)).mpr x.1.1.2
  have rb : (reflEdgePerm h) ∘ (rainbow h).toFun ∘ (reflEdgePerm h).symm = (rainbow h).toFun := by
    funext i
    exact Fin.rev_rev i.rev
  rw [rb] at conn
  refine ⟨(⟨actReflEdge h P, conn⟩, (P p).rev), ?_⟩
  change (P p).rev < (P (P p).rev.rev).rev ∧ _ ∧
    ∀ a, a < (P p).rev → ¬ (P (P p).rev.rev).rev < (P a.rev).rev
  rw [Fin.rev_rev, P.involutive]
  refine ⟨Fin.rev_lt_rev.mpr x.2.1, rfl, ?_⟩
  intro a ha hb
  have lt : P p < a.rev := Fin.rev_lt_rev.mp (by simpa using ha : a.rev.rev < (P p).rev)
  exact x.2.2.2 (P a.rev) (Fin.rev_lt_rev.mp hb) (by change P p < P (P a.rev); rwa [P.involutive])

/-- Reflection pairs marked rainbow diagrams at odd order greater than one. -/
theorem markedSemiMeanderCount_even (h : ℕ) (hh : 3 ≤ h) (hodd : h % 2 = 1) :
    markedSemiMeanderCount h % 2 = 0 := by
  let e : SemiMarked h ≃ (P : SemiMeander h) × Mark P.1 :=
    ⟨fun x ↦ ⟨x.1.1, x.1.2, x.2⟩, fun x ↦ ⟨(x.1, x.2.1), x.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have inv : Function.Involutive (@reverseSemiMark h) := by
    intro x
    apply Subtype.ext
    refine Prod.ext (Subtype.ext (mirror_twice _)) ?_
    change (x.1.1.1 (x.1.1.1 x.1.2).rev.rev).rev.rev = _
    rw [Fin.rev_rev, Fin.rev_rev, x.1.1.1.involutive]
  have even := card_mod_two_of_free_involution _ inv
    (fun x eq ↦ semi_mirror_free hh x.1.1 (congrArg (fun y : SemiMarked h ↦ y.1.1.1) eq))
  rw [Fintype.card_congr e, Fintype.card_sigma] at even
  have nonzero : h ≠ 0 := fun eq ↦ Nat.zero_ne_one (by simpa only [eq, Nat.zero_mod] using hodd)
  simpa only [markedSemiMeanderCount, nonzero, ↓reduceIte, mark_card] using even

/-! ## Height-one gaps away from the middle

The reflection through the centers of the two blocks pairs the diagrams at each odd gap.
The gaps on opposite sides of the midpoint have equal counts by reversal.
-/

private abbrev Crossing {h : ℕ} (P : NCMatching h) (j : Fin (2 * h)) :=
  { i : Fin (2 * h) // i < j ∧ j ≤ P i }

private theorem crossing_card {h : ℕ} (P : NCMatching h) (j : Fin (2 * h)) :
    Fintype.card (Crossing P j) = (crossing P j).card := by
  simp [crossing, Fintype.card_subtype]

private theorem crossing_parity {h : ℕ} (P : NCMatching h) (j : Fin (2 * h)) :
    j.val ≡ (crossing P j).card [MOD 2] := by
  let inc (i : Fin j.val) : Fin (2 * h) := ⟨i.val, i.isLt.trans j.isLt⟩
  let f (i : Fin j.val) : Fin j.val :=
    if h : (P (inc i)).val < j.val then ⟨(P (inc i)).val, h⟩ else i
  have image (i : Fin j.val) (hin : (P (inc i)).val < j.val) : inc (f i) = P (inc i) := by
    simp only [f, hin, ↓reduceDIte, inc]
  have hi (i) : (P (inc (f i))).val < j.val ↔ (P (inc i)).val < j.val := by
    by_cases t : (P (inc i)).val < j.val
    · rw [image i t, P.involutive]
      exact iff_of_true i.isLt t
    · simp only [f, t, ↓reduceDIte]
  have inv (i) : f (f i) = i := by
    by_cases t : (P (inc i)).val < j.val
    · apply Fin.ext
      have e := image (f i) ((hi i).mpr t)
      rw [image i t, P.involutive] at e
      exact (congrArg Fin.val e :)
    · simp only [f, t, ↓reduceDIte]
  have fixed (i) : f i = i ↔ j ≤ P (inc i) := by
    by_cases t : (P (inc i)).val < j.val
    · have ne : f i ≠ i := fun he ↦ P.no_fixed _ ((image i t).symm.trans (congrArg inc he))
      simp [ne, Fin.le_def, t.not_ge]
    · simp only [f, t, ↓reduceDIte, Fin.le_def, le_of_not_gt t]
  let e : {i // f i = i} ≃ Crossing P j :=
    ⟨fun i ↦ ⟨inc i.1, i.1.isLt, (fixed _).mp i.2⟩,
      fun i ↦ ⟨⟨i.1.val, i.2.1⟩, (fixed _).mpr i.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  simpa only [Fintype.card_fin, Fintype.card_congr e, crossing_card] using
    card_mod_two_of_involution f inv

private abbrev Level (h : ℕ) (j : Fin (2 * h)) :=
  { x : ClosedMeander h // (crossing x.1.2 j).card = 1 }

private def axisSite {h : ℕ} (j : Fin (2 * h)) :=
  rotPerm h j.val * reflEdgePerm h

private theorem axis_val {h : ℕ} (i j : Fin (2 * h)) :
    (axisSite j i).val = if i < j then j.val - (i.val + 1) else 2 * h + j.val - (i.val + 1) := by
  change (rotPerm h j.val i.rev).val = _
  rw [rotPerm_val, Fin.val_rev]
  have hi := i.isLt
  have hj := j.isLt
  split_ifs with lt
  · change i.val < j.val at lt
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · change ¬ i.val < j.val at lt
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

private theorem axis_mem {h : ℕ} (i j : Fin (2 * h)) : axisSite j i < j ↔ i < j := by
  simp only [Fin.lt_def, axis_val]
  split <;> have := i.isLt <;> omega

private theorem axis_inv {h : ℕ} (j : Fin (2 * h)) : Function.Involutive (axisSite j) := by
  intro i
  apply Fin.ext
  simp only [axis_val, axis_mem]
  split <;> have := i.isLt <;> have := j.isLt <;> simp_all only [Fin.lt_def] <;> omega

private def axisPage {h : ℕ} (j : Fin (2 * h)) (P : NCMatching h) :=
  actRot h j.val (actReflEdge h P)

private theorem axis_partner {h : ℕ} (i j : Fin (2 * h)) (P : NCMatching h) :
    axisPage j P (axisSite j i) = axisSite j (P i) := by
  change actRot h j.val (actReflEdge h P) (rotPerm h j.val i.rev) = _
  rw [actRot_apply, Equiv.symm_apply_apply]
  change rotPerm h j.val (P i.rev.rev).rev = _
  rw [Fin.rev_rev]
  rfl

private theorem axis_page_twice {h : ℕ} (j : Fin (2 * h)) (P : NCMatching h) :
    axisPage j (axisPage j P) = P := by
  apply NCMatching.ext
  funext i
  obtain ⟨i, rfl⟩ := (axisSite j).surjective i
  obtain ⟨i, rfl⟩ := (axisSite j).surjective i
  rw [axis_partner, axis_partner, axis_inv j, axis_inv j]

private def axisLevel {h : ℕ} {j : Fin (2 * h)} (x : Level h j) : Level h j := by
  let P := x.1.1.2
  let e := (axisSite j).subtypeEquiv (p := fun i ↦ i < j ∧ j ≤ P i)
    (q := fun i ↦ i < j ∧ j ≤ axisPage j P i) (fun i ↦ by
      simp only [axis_partner, axis_mem, ← not_lt, axis_mem])
  refine ⟨ClosedMeander.actRot h j.val (ClosedMeander.actReflEdge h x.1), ?_⟩
  change (crossing (axisPage j P) j).card = 1
  rw [← crossing_card, ← Fintype.card_congr e, crossing_card]
  exact x.2

private theorem axisLevel_free {h : ℕ} (hh : 2 ≤ h) (j : Fin (2 * h))
    (x : Level h j) : axisLevel x ≠ x := by
  intro eq
  have par := crossing_parity x.1.1.2 j
  rw [x.2] at par
  change j.val % 2 = 1 at par
  let z : Fin (2 * h) := ⟨j.val / 2, by have := j.isLt; omega⟩
  have fix : axisSite j z = z := by
    apply Fin.ext
    simp only [axis_val, show z < j by change j.val / 2 < j.val; omega, ↓reduceIte]
    dsimp [z]
    omega
  have partner (P : NCMatching h) (eqn : axisPage j P = P) : (P z).val = h + j.val / 2 := by
    have e := axis_partner z j P
    rw [fix, eqn] at e
    have same := congrArg Fin.val e
    rw [axis_val] at same
    have hn := P.no_fixed z
    have ne : (P z).val ≠ j.val / 2 := fun he ↦ hn (Fin.ext he)
    split at same <;> have := (P z).isLt <;> have := j.isLt <;> omega
  have p := partner _ (show axisPage j x.1.1.1 = _ from
    congrArg (fun y : Level h j ↦ y.1.1.1) eq)
  have q := partner _ (show axisPage j x.1.1.2 = _ from
    congrArg (fun y : Level h j ↦ y.1.1.2) eq)
  have := x.1.2.card_eq_two_of_shared x.1.1.1.involutive x.1.1.2.involutive
    (x.1.1.1.no_fixed z).symm rfl (Fin.ext (q.trans p.symm))
  omega

private theorem level_even {h : ℕ} (hh : 2 ≤ h) (j : Fin (2 * h)) :
    Fintype.card (Level h j) % 2 = 0 := by
  apply card_mod_two_of_free_involution axisLevel _ (axisLevel_free hh j)
  intro x
  exact Subtype.ext (Subtype.ext (Prod.ext (axis_page_twice _ _) (axis_page_twice _ _)))

private theorem mirror_crossing {h : ℕ} (P : NCMatching h) (j k : Fin (2 * h))
    (hk : k.val + j.val = 2 * h) :
    (crossing (actReflEdge h P) k).card = (crossing P j).card := by
  let M := actReflEdge h P
  have mate (i : Fin (2 * h)) : M (P i).rev = i.rev := by
    change (P (P i).rev.rev).rev = i.rev
    rw [Fin.rev_rev, P.involutive]
  have side (i : Fin (2 * h)) : i.rev < k ↔ j ≤ i := by
    simp only [Fin.lt_def, Fin.le_def, Fin.val_rev]
    have := i.isLt
    omega
  let e : Crossing P j ≃ Crossing M k :=
    { toFun := fun i ↦ ⟨(P i.1).rev, (side _).mpr i.2.2,
        by rw [mate, ← not_lt, side]; exact i.2.1.not_ge⟩
      invFun := fun i ↦ ⟨P i.1.rev, by
        have ge := i.2.2
        change k ≤ (P i.1.rev).rev at ge
        exact lt_of_not_ge (fun le ↦ ge.not_gt ((side _).mpr le)), by
          rw [P.involutive]
          exact (side _).mp (by simpa using i.2.1 : i.1.rev.rev < k)⟩
      left_inv := fun i ↦ Subtype.ext (by
        change P (P i.1).rev.rev = _; rw [Fin.rev_rev, P.involutive])
      right_inv := fun i ↦ Subtype.ext (by change (P (P i.1.rev)).rev = _; rw [P.involutive,
        Fin.rev_rev]) }
  exact (crossing_card M k).symm.trans ((Fintype.card_congr e).symm.trans (crossing_card P j))

private theorem level_mirror {h : ℕ} (j k : Fin (2 * h)) (hk : k.val + j.val = 2 * h) :
    Fintype.card (Level h j) = Fintype.card (Level h k) := by
  exact Fintype.card_congr ((ClosedMeander.actReflEdge h).subtypeEquiv
    (p := fun x ↦ (crossing x.1.2 j).card = 1)
    (q := fun x ↦ (crossing x.1.2 k).card = 1)
    (fun x ↦ by
      change _ ↔ (crossing (actReflEdge h x.1.2) k).card = 1
      rw [mirror_crossing _ _ _ hk]))

private theorem level_at_even {h : ℕ} (j : Fin (2 * h)) (he : j.val % 2 = 0) :
    Fintype.card (Level h j) = 0 := by
  apply Fintype.card_eq_zero_iff.mpr
  refine ⟨fun x ↦ ?_⟩
  have e := crossing_parity x.1.1.2 j
  rw [x.2] at e
  unfold Nat.ModEq at e
  omega

private theorem height_at_center (h : ℕ) (hh : 2 ≤ h) :
    openHeightOneGapCount h ≡ Fintype.card (Level h ⟨h, by omega⟩) [MOD 4] := by
  let C (j : Fin (2 * h)) := Fintype.card (Level h j)
  let mid : Fin (2 * h) := ⟨h, by omega⟩
  let A (j : Fin (2 * h)) := if j.val < h then C j else 0
  have sum : openHeightOneGapCount h = ∑ j, C j := by
    change _ = ∑ j, Fintype.card { x : ClosedMeander h // (crossing x.1.2 j).card = 1 }
    simp only [Fintype.card_subtype, openHeightOneGapCount]
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
  have eqn (j : Fin (2 * h)) :
      C j = A j + A (reflVertexPerm h j) + (if j = mid then C mid else 0) := by
    have jlt := j.isLt
    have val := reflVertexPerm_val h j
    by_cases zero : j.val = 0
    · have empty : C j = 0 := level_at_even j (by rw [zero])
      have fix : reflVertexPerm h j = j := Fin.ext (by simpa only [zero, ↓reduceIte] using val)
      have ne : j ≠ mid := fun e ↦ (show j.val ≠ h by omega) (congrArg Fin.val e)
      simp [A, fix, empty, ne]
    have val' : (reflVertexPerm h j).val = 2 * h - j.val := by
      simpa only [zero, ↓reduceIte] using val
    have mir : C j = C (reflVertexPerm h j) := level_mirror _ _ (by omega)
    rcases lt_trichotomy j.val h with lt | eq | gt
    · simp [A, lt, show ¬ (reflVertexPerm h j).val < h by omega,
        show j ≠ mid from fun e ↦ lt.ne (congrArg Fin.val e)]
    · have e : j = mid := Fin.ext eq
      simp [A, e, mid, show (reflVertexPerm h mid).val = h by rw [← e]; omega]
    · simp [A, gt.not_gt, show (reflVertexPerm h j).val < h by omega,
        show j ≠ mid from fun e ↦ gt.ne' (congrArg Fin.val e), mir]
  have even : 2 ∣ ∑ j, A j := Finset.dvd_sum fun j _ ↦ by
    dsimp [A]
    split
    · exact Nat.dvd_of_mod_eq_zero (level_even hh j)
    · exact dvd_zero _
  have tot := congrArg (fun f : Fin (2 * h) → ℕ ↦ ∑ j, f j) (funext eqn)
  simp only [Finset.sum_add_distrib, Equiv.sum_comp (reflVertexPerm h) A,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at tot
  rw [sum]
  change (∑ j, C j) % 4 = C mid % 4
  omega

/-- At even order no central gap has height one and the other gaps contribute in fours. -/
theorem openHeightOneGapCount_even_mod_four (h : ℕ) (hh : 2 ≤ h) (hev : h % 2 = 0) :
    openHeightOneGapCount h ≡ 0 [MOD 4] := by
  simpa only [level_at_even (⟨h, by omega⟩ : Fin (2 * h)) hev] using height_at_center h hh

/-! ## Reversal on a pair of lower returns -/

private abbrev TwoGaps (h : ℕ) :=
  { x : ClosedMeander h × Fin (2 * h) × Fin (2 * h) //
    (0 < x.2.1.val ∧ Return x.1.1.2 x.2.1.val) ∧
    (0 < x.2.2.val ∧ Return x.1.1.2 x.2.2.val) ∧ x.2.1 < x.2.2 }

private def twoGapSigma (h : ℕ) :
    TwoGaps h ≃ (x : ClosedMeander h) × { p : Gap x.1.2 × Gap x.1.2 // p.1 < p.2 } where
  toFun x := ⟨x.1.1, (⟨x.1.2.1, x.2.1⟩, ⟨x.1.2.2, x.2.2.1⟩), x.2.2.2⟩
  invFun x := ⟨(x.1, x.2.1.1.1, x.2.1.2.1), x.2.1.1.2, x.2.1.2.2, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem ordered_card {α : Type*} [LinearOrder α] [Fintype α] :
    Fintype.card { p : α × α // p.1 < p.2 } = (Fintype.card α).choose 2 := by
  simpa [Fintype.card_subtype] using Finset.card_product_filter_lt (s := (Finset.univ : Finset α))

private theorem twoGap_card (h : ℕ) (hh : 1 ≤ h) :
    Fintype.card (TwoGaps h) = openTwoLowerReturnsCount h := by
  rw [Fintype.card_congr (twoGapSigma h), Fintype.card_sigma, openTwoLowerReturnsCount]
  apply Finset.sum_congr rfl
  intro x _
  rw [ordered_card]
  congr 1
  have := gap_card hh x.1.2
  omega

private def reverseTwo {h : ℕ} (x : TwoGaps h) : TwoGaps h :=
  ⟨(ClosedMeander.actReflEdge h x.1.1, flipGap _ x.2.2.1.1, flipGap _ x.2.1.1),
    ⟨Nat.sub_pos_of_lt x.1.2.2.isLt, reverse_return _ x.2.2.1.2⟩,
    ⟨Nat.sub_pos_of_lt x.1.2.1.isLt, reverse_return _ x.2.1.2⟩, by
      change 2 * h - x.1.2.2.val < 2 * h - x.1.2.1.val
      have a : x.1.2.1.val < x.1.2.2.val := x.2.2.2
      have b := x.1.2.2.isLt
      omega⟩

private abbrev MirrorPair (h : ℕ) :=
  { x : ClosedMeander h // ClosedMeander.actReflEdge h x = x }

private abbrev MirrorPrefix (h : ℕ) :=
  { x : MirrorPair h × Fin h // 0 < x.2.val ∧ Return x.1.1.1.2 x.2.val }

private def mirrorPrefixEquiv (h : ℕ) : { x : TwoGaps h // reverseTwo x = x } ≃ MirrorPrefix h where
  toFun x := by
    let i := x.1.1.2.1
    let j := x.1.1.2.2
    have lt : i.val < j.val := x.1.2.2.2
    have eq : 2 * h - j.val = i.val := congrArg (fun z : TwoGaps h ↦ z.1.2.1.val) x.2
    exact ⟨(⟨x.1.1.1, congrArg (fun z : TwoGaps h ↦ z.1.1) x.2⟩, ⟨i.val, by omega⟩),
      x.1.2.1⟩
  invFun x := by
    let i : Fin (2 * h) := ⟨x.1.2.val, by have := x.1.2.isLt; omega⟩
    let j := flipGap i x.2.1
    let P := x.1.1.1.1.2
    have symm : actReflEdge h P = P := congrArg (fun y : ClosedMeander h ↦ y.1.2) x.1.1.2
    have ret : Return P j.val := symm ▸ reverse_return P (j := i) x.2.2
    have lt : i < j := by change x.1.2.val < 2 * h - x.1.2.val; have := x.1.2.isLt; omega
    refine ⟨⟨(x.1.1.1, i, j), x.2, ⟨Nat.sub_pos_of_lt i.isLt, ret⟩, lt⟩, ?_⟩
    apply Subtype.ext
    refine Prod.ext x.1.1.2 (Prod.ext (Fin.ext ?_) rfl)
    change 2 * h - (2 * h - i.val) = i.val
    have := i.isLt
    omega
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext rfl (Prod.ext rfl ?_)
    exact (congrArg (fun z : TwoGaps h ↦ z.1.2.2) x.2 :)
  right_inv _ := rfl

private theorem twoGap_parity (h : ℕ) (hh : 1 ≤ h) :
    openTwoLowerReturnsCount h ≡ Fintype.card (MirrorPrefix h) [MOD 2] := by
  rw [← twoGap_card _ hh, ← Fintype.card_congr (mirrorPrefixEquiv h)]
  apply card_mod_two_of_involution
  intro x
  apply Subtype.ext
  refine Prod.ext (Subtype.ext (Prod.ext (mirror_twice _) (mirror_twice _))) (Prod.ext ?_ ?_)
  all_goals apply Fin.ext; dsimp [reverseTwo, flipGap]; omega

namespace ReturnFold

private abbrev Page := ReflectionFold.Page
private abbrev double {n : ℕ} := @ReflectionFold.double n

private def L {n : ℕ} (i : Fin n) : Fin (2 * n) := ⟨i.val, by have := i.isLt; omega⟩
private def U {n : ℕ} (i : Fin n) : Fin (2 * n) := (L i).rev

private theorem sides {n : ℕ} (x : Fin (2 * n)) : (∃ i, x = L i) ∨ ∃ i, x = U i := by
  by_cases h : x.val < n
  · exact .inl ⟨⟨_, h⟩, rfl⟩
  · have hx : x.rev.val < n := by simp only [Fin.rev]; have := x.isLt; omega
    exact .inr ⟨⟨_, hx⟩, (Fin.rev_rev x).symm⟩

private theorem lu {n : ℕ} (i j : Fin n) : L i < U j := by
  change i.val < 2 * n - (j.val + 1)
  have := i.isLt
  have := j.isLt
  omega

private theorem ll {n : ℕ} (i j : Fin n) : L i < L j ↔ i < j := Iff.rfl

private theorem uu {n : ℕ} (i j : Fin n) : U i < U j ↔ j < i := Fin.rev_lt_rev

private theorem leq {n : ℕ} (i j : Fin n) : L i = L j ↔ i = j :=
  ⟨fun h ↦ Fin.ext (congrArg (fun x : Fin (2 * n) ↦ x.val) h), congrArg L⟩

private theorem ueq {n : ℕ} (i j : Fin n) : U i = U j ↔ i = j :=
  Fin.rev_injective.eq_iff.trans (leq i j)

private def foldSite {n : ℕ} (i : Fin (2 * n)) : Fin n :=
  if h : i.val < n then ⟨_, h⟩ else ⟨i.rev.val, by simp only [Fin.rev]; have := i.isLt; omega⟩

private theorem foldL {n : ℕ} (i : Fin n) : foldSite (L i) = i := by
  simp [foldSite, L, i.isLt]

private theorem foldU {n : ℕ} (i : Fin n) : foldSite (U i) = i := by
  have h : ¬ (U i).val < n := by change ¬ 2 * n - (i.val + 1) < n; have := i.isLt; omega
  simp only [foldSite, h, ↓reduceDIte]
  simp [U, L]

private def partner {n : ℕ} (Q : Page n) (i : Fin (2 * n)) : Fin (2 * n) :=
  let j := foldSite i
  if Q.partner j = j then i.rev else if i.val < n then L (Q.partner j) else U (Q.partner j)

private theorem partnerL {n : ℕ} (Q : Page n) (j : Fin n) :
    partner Q (L j) = if Q.partner j = j then U j else L (Q.partner j) := by
  simp [partner, L, U, j.isLt, foldSite]

private theorem partnerU {n : ℕ} (Q : Page n) (j : Fin n) :
    partner Q (U j) = if Q.partner j = j then L j else U (Q.partner j) := by
  have h : ¬ (U j).val < n := by change ¬ 2 * n - (j.val + 1) < n; have := j.isLt; omega
  simp only [partner, foldU, h, ↓reduceIte]
  rw [show (U j).rev = L j from Fin.rev_rev _]

private theorem eqLL {n : ℕ} (Q : Page n) (i j : Fin n) :
    partner Q (L i) = L j ↔ Q.partner i ≠ i ∧ Q.partner i = j := by
  by_cases h : Q.partner i = i <;> simp [partnerL, h, (lu j i).ne', leq]

private theorem eqLU {n : ℕ} (Q : Page n) (i j : Fin n) :
    partner Q (L i) = U j ↔ Q.partner i = i ∧ i = j := by
  by_cases h : Q.partner i = i <;> simp [partnerL, h, (lu _ j).ne, ueq]

private theorem double_refl {n : ℕ} (Q : Page n) : actReflEdge n (double Q) = double Q := by
  apply NCMatching.ext
  funext x
  change (partner Q x.rev).rev = partner Q x
  rcases sides x with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · change (partner Q (U i)).rev = _
    rw [partnerU, partnerL]
    split_ifs <;> simp [U]
  · change (partner Q (L i).rev.rev).rev = _
    rw [Fin.rev_rev, partnerL, partnerU]
    split_ifs <;> simp [U]

private theorem mirror_cross {n : ℕ} (P : NCMatching n) (hr : actReflEdge n P = P)
    {i j : Fin n} (eqn : P (L i) = U j) : i = j := by
  have comm (i) : P (U i) = (P (L i)).rev := by
    have e := congrArg (fun Q : NCMatching n ↦ Q (U i)) hr
    change (P (L i).rev.rev).rev = _ at e
    simpa only [Fin.rev_rev] using e.symm
  have eji : P (U j) = L i := eqn ▸ P.involutive _
  have rev : P (L j) = U i := by
    have eq' := congrArg Fin.rev ((comm j).symm.trans eji)
    simpa only [U, Fin.rev_rev] using eq'
  rcases lt_trichotomy i j with lt | eq | gt
  · exact False.elim (P.noncrossing _ _ _ _ lt (lu _ _) ((uu _ _).mpr lt) eqn rev)
  · exact eq
  · exact False.elim (P.noncrossing _ _ _ _ gt (lu _ _) ((uu _ _).mpr gt) rev eqn)

private def restrictPage {n : ℕ} (P : NCMatching n) (hr : actReflEdge n P = P) : Page n := by
  let q (i : Fin n) := foldSite (P (L i))
  have left (i j) (h : P (L i) = L j) : q i = j := by simp [q, h, foldL]
  have fixed (i j) (h : P (L i) = U j) : q i = i := by
    rw [mirror_cross P hr h] at *
    simp [q, h, foldU]
  have internal {i} (h : q i ≠ i) : P (L i) = L (q i) := by
    rcases sides (P (L i)) with ⟨j, eqn⟩ | ⟨j, eqn⟩
    · rw [left i j eqn, eqn]
    · exact False.elim (h (fixed i j eqn))
  have cross {i} (h : q i = i) : P (L i) = U i := by
    rcases sides (P (L i)) with ⟨j, eqn⟩ | ⟨j, eqn⟩
    · exact False.elim (P.no_fixed _ (eqn.trans (congrArg L ((left i j eqn).symm.trans h))))
    · exact eqn.trans (congrArg U (mirror_cross P hr eqn).symm)
  refine ⟨q, ?_, ?_, ?_⟩
  · intro i
    by_cases h : q i = i
    · rw [h, h]
    · exact left _ _ ((internal h) ▸ P.involutive (L i))
  · intro a b c d hab hbc hcd hac hbd
    have edge {i j} (h : i ≠ j) (e : q i = j) : P (L i) = L j :=
      (internal (fun eqn ↦ h (eqn.symm.trans e))).trans (congrArg L e)
    exact P.noncrossing _ _ _ _ hab hbc hcd (edge (hab.trans hbc).ne hac)
      (edge (hbc.trans hcd).ne hbd)
  · intro i hi a ⟨lt, gt⟩
    exact P.noncrossing _ _ _ _ lt gt (lu _ _) (internal (lt.trans gt).ne') (cross hi)

private theorem double_restrict {n : ℕ} (P : NCMatching n) (hr : actReflEdge n P = P) :
    double (restrictPage P hr) = P := by
  let Q := restrictPage P hr
  have left (i : Fin n) : partner Q (L i) = P (L i) := by
    rcases sides (P (L i)) with ⟨j, h⟩ | ⟨j, h⟩
    · rw [h, eqLL]
      have ne : j ≠ i := fun e ↦ P.no_fixed (L i) (h.trans (congrArg L e))
      change foldSite (P (L i)) ≠ i ∧ foldSite (P (L i)) = j
      simp [h, foldL, ne]
    · rw [h, eqLU]
      have eqn := mirror_cross P hr h
      change foldSite (P (L i)) = i ∧ i = j
      exact ⟨(congrArg foldSite h).trans ((foldU j).trans eqn.symm), eqn⟩
  apply NCMatching.ext
  funext x
  rcases sides x with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact left i
  · have symm (A : NCMatching n) (h : actReflEdge n A = A) : A (U i) = (A (L i)).rev := by
      have e := congrArg (fun M : NCMatching n ↦ M (U i)) h
      change (A (L i).rev.rev).rev = _ at e
      simpa only [Fin.rev_rev] using e.symm
    exact (symm _ (double_refl Q)).trans ((congrArg Fin.rev (left i)).trans (symm _ hr).symm)

private theorem restrict_double {n : ℕ} (Q : Page n) :
    restrictPage (double Q) (double_refl Q) = Q := by
  apply ReflectionFold.Page.ext
  funext i
  change foldSite (partner Q (L i)) = _
  rw [partnerL]
  split_ifs with h <;> simp [foldL, foldU, *]

private def pageOf {n : ℕ} (Q : NCPartialMatching n) : Page n :=
  ⟨Q, Q.involutive, Q.noncrossing, fun _ h _ ⟨ha, hb⟩ ↦ Q.exposed_fixed _ _ ha hb h⟩

private def partialOf {n : ℕ} (Q : Page n) : NCPartialMatching n :=
  ⟨Q.partner, Q.inv, Q.nc, fun _ _ ha hb h ↦ Q.exposed _ h _ ⟨ha, hb⟩⟩

private theorem fold_proj {n : ℕ} (Q : Page n) (i : Fin (2 * n)) :
    foldSite (double Q i) = Q.partner (foldSite i) := by
  change foldSite (partner Q i) = _
  rcases sides i with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> by_cases h : Q.partner i = i <;>
    simp [partnerL, partnerU, h, foldL, foldU]

private theorem fold_connected {n : ℕ} (P Q : Page n) {a : Fin n} (ha : Q.partner a = a) :
    IsOverlayConnected (double P) (double Q) ↔ IsOverlayConnected P.partner Q.partner := by
  apply isOverlayConnected_cover_iff (double P).involutive (double Q).involutive P.inv Q.inv
    foldSite (fun i ↦ ⟨L i, foldL i⟩) (fold_proj P) (fold_proj Q) (L a)
  intro y hy
  rcases sides y with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;> simp only [foldL, foldU] at hy <;> subst j
  · exact .refl
  · exact .single (.inr (by change U a = partner Q (L a); simp [partnerL, ha]))

private def Half (n : ℕ) := { pq : NCPartialMatching n × NCPartialMatching n //
  IsOverlayConnected pq.1 pq.2 ∧ ((∃ i, pq.1 i = i) ∨ ∃ i, pq.2 i = i) }
  deriving Fintype, DecidableEq

private theorem double_conn {n : ℕ} (hn : 0 < n) (P Q : Page n) :
    IsOverlayConnected (double P) (double Q) ↔ IsOverlayConnected P.partner Q.partner ∧
      ((∃ i, P.partner i = i) ∨ ∃ i, Q.partner i = i) := by
  have equiv (h : (∃ i, P.partner i = i) ∨ ∃ i, Q.partner i = i) :
      IsOverlayConnected (double P) (double Q) ↔ IsOverlayConnected P.partner Q.partner := by
    rcases h with ⟨a, ha⟩ | ⟨a, ha⟩
    · exact ⟨fun hc ↦ ((fold_connected Q P ha).mp hc.symm).symm,
        fun hc ↦ ((fold_connected Q P ha).mpr hc.symm).symm⟩
    · exact fold_connected P Q ha
  constructor
  · intro hc
    suffices h : (∃ i, P.partner i = i) ∨ ∃ i, Q.partner i = i from ⟨(equiv h).mp hc, h⟩
    by_contra! h
    let z : Fin n := ⟨0, hn⟩
    have all (i : Fin (2 * n)) : ∃ j, i = L j := by
      induction hc (L z) i with
      | refl => exact ⟨_, rfl⟩
      | tail _ step ih =>
        obtain ⟨j, rfl⟩ := ih
        rcases step with rfl | rfl
        · exact ⟨P.partner j, by change partner P (L j) = _; simp [partnerL, h.1 j]⟩
        · exact ⟨Q.partner j, by change partner Q (L j) = _; simp [partnerL, h.2 j]⟩
    obtain ⟨j, hj⟩ := all (U z)
    exact (lu j z).ne' hj
  · rintro ⟨hc, h⟩
    exact (equiv h).mpr hc

private def mirrorEquiv (h : ℕ) (hh : 1 ≤ h) : MirrorPair h ≃ Half h where
  toFun x := by
    let P := restrictPage x.1.1.1 (congrArg (fun y : ClosedMeander h ↦ y.1.1) x.2)
    let Q := restrictPage x.1.1.2 (congrArg (fun y : ClosedMeander h ↦ y.1.2) x.2)
    refine ⟨(partialOf P, partialOf Q), (double_conn hh P Q).mp ?_⟩
    have p : double P = x.1.1.1 := double_restrict _ _
    have q : double Q = x.1.1.2 := double_restrict _ _
    exact p.symm ▸ q.symm ▸ x.1.2
  invFun x := ⟨⟨(double (pageOf x.1.1), double (pageOf x.1.2)),
    (double_conn hh _ _).mpr x.2⟩, Subtype.ext (Prod.ext (double_refl _) (double_refl _))⟩
  left_inv x := by
    apply Subtype.ext
    exact Subtype.ext (Prod.ext (double_restrict _ (congrArg (fun y : ClosedMeander h ↦ y.1.1) x.2))
      (double_restrict _ (congrArg (fun y : ClosedMeander h ↦ y.1.2) x.2)))
  right_inv x := by
    apply Subtype.ext
    exact Prod.ext (congrArg partialOf (restrict_double (pageOf x.1.1)))
      (congrArg partialOf (restrict_double (pageOf x.1.2)))

private def PerfectPrefix {h : ℕ} (P : NCPartialMatching h) (k : ℕ) :=
  Return P k ∧ ∀ i, i.val < k → P i ≠ i

private instance {h : ℕ} (P : NCPartialMatching h) (k : ℕ) : Decidable (PerfectPrefix P k) := by
  unfold PerfectPrefix
  infer_instance

private abbrev Prefix (h : ℕ) :=
  { x : Half h × Fin h // 0 < x.2.val ∧ PerfectPrefix x.1.1.2 x.2.val }

private theorem double_prefix {h : ℕ} (Q : Page h) (k : Fin h) :
    Return (double Q) k.val ↔ PerfectPrefix (partialOf Q) k.val := by
  have upper (i : Fin h) : ¬ (U i).val < k.val := by
    have := k.isLt
    have := i.isLt
    change ¬ 2 * h - (i.val + 1) < k.val
    omega
  constructor
  · intro ret
    have free (i : Fin h) (lt : i.val < k.val) : Q.partner i ≠ i := by
      intro eq
      have hyp := (ret (L i)).mp lt
      change (partner Q (L i)).val < _ at hyp
      rw [partnerL] at hyp
      simp only [eq, ↓reduceIte, upper] at hyp
    refine ⟨fun i ↦ ?_, free⟩
    change i.val < k.val ↔ (Q.partner i).val < k.val
    by_cases eq : Q.partner i = i
    · rw [eq]
    · have hyp := ret (L i)
      change i.val < k.val ↔ (partner Q (L i)).val < k.val at hyp
      rw [partnerL] at hyp
      simp only [eq, ↓reduceIte] at hyp
      exact hyp
  · rintro ⟨ret, free⟩ x
    rcases sides x with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · change i.val < k.val ↔ (partner Q (L i)).val < k.val
      rw [partnerL]
      by_cases eq : Q.partner i = i
      · simp only [eq, ↓reduceIte, upper, iff_false]
        exact fun hi ↦ free _ hi eq
      · simp only [eq, ↓reduceIte]
        exact ret i
    · change (U i).val < k.val ↔ (partner Q (U i)).val < k.val
      rw [partnerU]
      split_ifs with eq
      · exact iff_of_false (upper _) (fun hi ↦ free i hi eq)
      · exact iff_of_false (upper _) (upper _)

private def prefixEquiv (h : ℕ) (hh : 1 ≤ h) : Prefix h ≃ MirrorPrefix h :=
  ((mirrorEquiv h hh).symm.prodCongr (Equiv.refl _)).subtypeEquiv
    (fun x ↦ and_congr_right fun _ ↦ (double_prefix (pageOf x.1.1.2) x.2).symm)

private theorem prefix_parity (h : ℕ) (hh : 1 ≤ h) :
    openTwoLowerReturnsCount h ≡ Fintype.card (Prefix h) [MOD 2] := by
  rw [Fintype.card_congr (prefixEquiv h hh)]
  exact twoGap_parity h hh

private theorem defect_mod {n : ℕ} (P : NCPartialMatching n) : P.defectCount % 2 = n % 2 := by
  have h := card_mod_two_of_involution P.toFun P.involutive
  unfold Nat.ModEq at h
  simpa [NCPartialMatching.defectCount, Fintype.card_subtype] using h.symm

private theorem fold_counts {n : ℕ} (hn : 0 < n) (P Q : Page n) (hq : ∃ a, Q.partner a = a)
    (hc : IsOverlayConnected P.partner Q.partner) :
    (partialOf P).defectCount = n % 2 ∧ (partialOf Q).defectCount = 2 - n % 2 := by
  have H := ReflectionFold.fixed_bound hn _ _ P.inv Q.inv hc
  simp only [Fintype.card_subtype] at H
  change (partialOf P).defectCount + (partialOf Q).defectCount ≤ 2 at H
  obtain ⟨a, ha⟩ := hq
  have pos : 0 < (partialOf Q).defectCount :=
    Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
  have hp := defect_mod (partialOf P)
  have hq := defect_mod (partialOf Q)
  omega

private theorem half_odd_counts {n : ℕ} (hn : n % 2 = 1) (x : Half n) :
    x.1.1.defectCount = 1 ∧ x.1.2.defectCount = 1 := by
  have h := ReflectionFold.fixed_bound (by omega : 0 < n) _ _ x.1.1.involutive
    x.1.2.involutive x.2.1
  simp only [Fintype.card_subtype] at h
  change x.1.1.defectCount + x.1.2.defectCount ≤ 2 at h
  have h₁ := defect_mod x.1.1
  have h₂ := defect_mod x.1.2
  omega

private theorem lower_exists {n : ℕ} (x : OpenMeander n) : ∃ i, x.1.2 i = i := by
  have pos : 0 < x.1.2.defectCount := by rw [x.2.2.1]; omega
  obtain ⟨i, hi⟩ := Finset.card_pos.mp pos
  exact ⟨i, (Finset.mem_filter.mp hi).2⟩

private def oddHalfEquiv (n : ℕ) (hn : n % 2 = 1) : Half n ≃ OpenMeander n :=
  ⟨fun x ↦ ⟨x.1, (half_odd_counts hn x).1.trans hn.symm,
      (half_odd_counts hn x).2.trans (by omega), x.2.1⟩,
    fun x ↦ ⟨x.1, x.2.2.2, .inr (lower_exists x)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private def evenHalfEquiv (h : ℕ) (hh : 0 < h) : Half (2 * h) ≃
    OpenMeander (2 * h) ⊕ OpenMeander (2 * h) := by
  have alt (x : Half (2 * h)) :
      (x.1.1.defectCount = 0 ∧ x.1.2.defectCount = 2) ∨
        (x.1.2.defectCount = 0 ∧ x.1.1.defectCount = 2) := by
    rcases x.2.2 with hp | hq
    · have hh := fold_counts (by omega : 0 < 2 * h) (pageOf x.1.2) (pageOf x.1.1) hp x.2.1.symm
      simp only [Nat.mul_mod_right, tsub_zero] at hh
      exact .inr hh
    · have hh := fold_counts (by omega : 0 < 2 * h) (pageOf x.1.1) (pageOf x.1.2) hq x.2.1
      simp only [Nat.mul_mod_right, tsub_zero] at hh
      exact .inl hh
  refine
    { toFun := fun x ↦ if eqn : x.1.1.defectCount = 0 then .inl
        ⟨x.1, by simpa using eqn, by have := alt x; simp only [Nat.mul_mod_right, tsub_zero]; omega,
          x.2.1⟩ else .inr
        ⟨(x.1.2, x.1.1), by simpa using ((alt x).resolve_left (fun h ↦ eqn h.1)).1,
          by simpa using ((alt x).resolve_left (fun h ↦ eqn h.1)).2, x.2.1.symm⟩
      invFun := fun z ↦ z.elim (fun x ↦ ⟨x.1, x.2.2.2, .inr (lower_exists x)⟩)
        (fun x ↦ ⟨(x.1.2, x.1.1), x.2.2.2.symm, .inl (lower_exists x)⟩)
      left_inv := fun x ↦ by dsimp only; split_ifs <;> rfl
      right_inv := ?_ }
  rintro (x | x)
  · dsimp only
    split_ifs with hh
    · rfl
    · change ¬ x.1.1.defectCount = 0 at hh
      exact False.elim (hh (by simpa using x.2.1))
  · have hl : x.1.2.defectCount = 2 := by simpa using x.2.2.1
    dsimp only
    split_ifs with hh
    · change x.1.2.defectCount = 0 at hh
      omega
    · rfl

private noncomputable def removeLast (m : ℕ) : ClosedMeander (m + 1) ≃ Half (2 * m + 1) :=
  ((ClosedMeander.actRot (m + 1) 1).trans
    (openMeanderOddEquivClosed (m + 1) (by omega)).symm).trans
    (oddHalfEquiv _ (by omega)).symm

private theorem delete_edge {m : ℕ} (x : ClosedMeander (m + 1)) (i j : Fin (2 * m + 1))
    (hne : i ≠ j) :
    ((openMeanderOddEquivClosed (m + 1) (by omega)).symm x).1.2 i = j ↔
      x.1.2 i.succ = j.succ := by
  let P := x.1.2
  let a := (P 0).pred (P.no_fixed 0)
  have pa : P a.succ = 0 := by dsimp [a]; rw [Fin.succ_pred, P.involutive]
  have nz (he : i ≠ a) : P i.succ ≠ 0 :=
    fun e ↦ he (Fin.succ_inj.mp (P.involutive.injective (e.trans pa.symm)))
  change (if he : i = a then i else (P i.succ).pred (nz he)) = j ↔ P i.succ = j.succ
  split_ifs with he
  · subst i
    simp [hne, pa, Ne.symm (Fin.succ_ne_zero j)]
  · rw [← Fin.succ_inj, Fin.succ_pred]

private theorem remove_edge {m : ℕ} (x : ClosedMeander (m + 1)) (i j : Fin (2 * m + 1))
    (ne : i ≠ j) : (removeLast m x).1.2 i = j ↔ x.1.2 i.castSucc = j.castSucc := by
  have rot (i : Fin (2 * m + 1)) : rotPerm (m + 1) 1 i.castSucc = i.succ := by
    apply Fin.ext
    rw [rotPerm_val, Nat.mod_eq_of_lt (by have := i.isLt; change i.val + 1 < _; omega)]
    rfl
  change ((openMeanderOddEquivClosed (m + 1) (by omega)).symm
    (ClosedMeander.actRot _ 1 x)).1.2 i = j ↔ _
  rw [delete_edge _ _ _ ne]
  change actRot (m + 1) 1 x.1.2 i.succ = j.succ ↔ _
  rw [← rot i, ← rot j, actRot_apply, Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq]

private theorem prefix_iff {n : ℕ} (P : NCPartialMatching n) (k : ℕ) :
    PerfectPrefix P k ↔ ∀ i, i.val < k → ∃ j, j.val < k ∧ i ≠ j ∧ P i = j := by
  constructor
  · rintro ⟨ret, free⟩ i hi
    exact ⟨P i, (ret i).mp hi, (free i hi).symm, rfl⟩
  · intro edges
    have ret (i) (hi : i.val < k) : (P i).val < k := by
      obtain ⟨j, hj, _, eq⟩ := edges i hi
      rwa [eq]
    refine ⟨fun i ↦ ⟨ret i, fun hi ↦ by have e := ret (P i) hi; rwa [P.involutive] at e⟩, ?_⟩
    intro i hi eq
    obtain ⟨j, _, ne, e⟩ := edges i hi
    exact ne (eq.symm.trans e)

private theorem remove_prefix {m : ℕ} (x : ClosedMeander (m + 1)) (k : ℕ) (hk : k ≤ 2 * m + 1) :
    PerfectPrefix (removeLast m x).1.2 k ↔ Return x.1.2 k := by
  rw [prefix_iff]
  constructor
  · intro edges
    have ret (i : Fin (2 * (m + 1))) (hi : i.val < k) : (x.1.2 i).val < k := by
      let a : Fin (2 * m + 1) := ⟨i.val, by omega⟩
      obtain ⟨j, hj, ne, eq⟩ := edges a hi
      have e : x.1.2 i = j.castSucc := (remove_edge x _ _ ne).mp eq
      rwa [e]
    exact fun i ↦ ⟨ret i, fun hi ↦ by have e := ret (x.1.2 i) hi; rwa [x.1.2.involutive] at e⟩
  · intro ret i hi
    have lt := (ret i.castSucc).mp hi
    let j : Fin (2 * m + 1) := ⟨(x.1.2 i.castSucc).val, by omega⟩
    have ne : i ≠ j := fun eq ↦ x.1.2.no_fixed i.castSucc (congrArg Fin.castSucc eq.symm)
    exact ⟨j, lt, ne, (remove_edge x i j ne).mpr rfl⟩

private noncomputable def oddPrefixEquiv (m : ℕ) :
    Prefix (2 * m + 1) ≃ (x : ClosedMeander (m + 1)) × Gap x.1.2 where
  toFun x := by
    let y := (removeLast m).symm x.1.1
    have e : removeLast m y = x.1.1 := (removeLast m).apply_symm_apply _
    exact ⟨y, x.1.2.castSucc, x.2.1, (remove_prefix y _ x.1.2.isLt.le).mp (e ▸ x.2.2)⟩
  invFun x := by
    have even := crossing_parity x.1.1.2 x.2.1
    rw [(return_empty _ _).mp x.2.2.2, Finset.card_empty] at even
    unfold Nat.ModEq at even
    have lt : x.2.1.val < 2 * m + 1 := by have := x.2.1.isLt; omega
    exact ⟨(removeLast m x.1, ⟨x.2.1.val, lt⟩), x.2.2.1, (remove_prefix x.1 _ lt.le).mpr x.2.2.2⟩
  left_inv x := Subtype.ext (Prod.ext ((removeLast m).apply_symm_apply _) rfl)
  right_inv x := by
    apply Sigma.ext ((removeLast m).symm_apply_apply _)
    refine (Subtype.heq_iff_coe_eq ?_).mpr rfl
    intro j
    change (_ ∧ Return (((removeLast m).symm (removeLast m x.1)).1.2) j.val) ↔ _
    rw [Equiv.symm_apply_apply]

private abbrev Starts {n : ℕ} (P : NCPartialMatching n) :=
  { j : Fin n // 0 < j.val ∧ PerfectPrefix P j.val }

private theorem mark_iff {h : ℕ} (P : NCMatching h) (p : Fin (2 * h)) :
    P.isExteriorArch p (P p) ↔ Return P p.val := by
  rw [return_empty]
  exact ((gap_empty (full P) p).trans (or_iff_left (P.no_fixed p))).symm

private theorem cut_start {h : ℕ} (hh : 1 ≤ h) (x : ClosedMeander h) (p : Mark x.1.2)
    (j : Fin (2 * h)) :
    PerfectPrefix (cutOpen hh x p).1.2 j.val ↔ Return x.1.2 j.val ∧ j ≤ p.1 := by
  let Q := x.1.2
  have lt : p.1 < Q p.1 := p.2.1
  have keep (le : j ≤ p.1) (i : Fin (2 * h)) (hi : i < j) :
      (cutOpen hh x p).1.2 i = Q i := by
    rw [cut_fun]
    simp only [(hi.trans_le le).ne, ((hi.trans_le le).trans lt).ne, or_self, ↓reduceIte, Q]
  constructor
  · rintro ⟨ret, free⟩
    have le : j ≤ p.1 := le_of_not_gt (fun hlt ↦ free _ hlt (by simp [cut_fun]))
    have inside (i : Fin (2 * h)) (hi : i.val < j.val) : (Q i).val < j.val := by
      rw [← keep le i hi]
      exact (ret i).mp hi
    exact ⟨fun i ↦ ⟨inside i, fun hi ↦ by have e := inside (Q i) hi; rwa [Q.involutive] at e⟩, le⟩
  · rintro ⟨ret, le⟩
    rw [prefix_iff]
    intro i hi
    exact ⟨Q i, (ret i).mp hi, (Q.no_fixed i).symm, keep le i hi⟩

private noncomputable def lowerStarts {h : ℕ} (hh : 1 ≤ h) (x : ClosedMeander h) :
    ((p : Mark x.1.2) × Starts (cutOpen hh x p).1.2) ≃
      { q : Gap x.1.2 × Gap x.1.2 // q.1 < q.2 } ⊕ Gap x.1.2 := by
  let Q := x.1.2
  let weak := { q : Gap Q × Gap Q // q.1 ≤ q.2 }
  let e : ((p : Mark Q) × Starts (cutOpen hh x p).1.2) ≃ weak :=
    { toFun := fun ⟨p, j⟩ ↦ by
        have v := (cut_start hh x p j.1).mp j.2.2
        exact ⟨(⟨j.1, j.2.1, v.1⟩, ⟨p.1, j.2.1.trans_le v.2, (mark_iff _ _).mp p.2⟩), v.2⟩
      invFun := fun q ↦
        let p : Mark Q := ⟨q.1.2.1, (mark_iff _ _).mpr q.1.2.2.2⟩
        ⟨p, q.1.1.1, q.1.1.2.1, (cut_start hh x p _).mpr ⟨q.1.1.2.2, q.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  apply e.trans
  exact
    { toFun := fun q ↦ if lt : q.1.1 < q.1.2 then .inl ⟨q.1, lt⟩ else .inr q.1.1
      invFun := fun z ↦ z.elim (fun q ↦ ⟨q.1, q.2.le⟩) (fun i ↦ ⟨(i, i), le_rfl⟩)
      left_inv := fun q ↦ by
        dsimp only
        split_ifs with lt
        · rfl
        · exact Subtype.ext (Prod.ext rfl (le_antisymm q.2 (le_of_not_gt lt)))
      right_inv := fun z ↦ by
        rcases z with q | i
        · simp only [Sum.elim_inl, q.2, ↓reduceDIte]
        · simp }

private theorem upperStarts {h : ℕ} (hh : 1 ≤ h) (x : ClosedMeander h) (p : Mark x.1.2) :
    Fintype.card (Starts (cutOpen hh x p).1.1) = Fintype.card (Gap x.1.1) := by
  have upper : (cutOpen hh x p).1.1 = full x.1.1 := by cases h with
    | zero => omega
    | succ _ => rfl
  rw [upper]
  exact Fintype.card_congr (Equiv.subtypeEquivRight (fun _ ↦ and_congr_right fun _ ↦
    and_iff_left (fun i _ ↦ x.1.1.no_fixed i)))

private def byHalf (n : ℕ) : Prefix n ≃ (x : Half n) × Starts x.1.2 :=
  ⟨fun x ↦ ⟨x.1.1, x.1.2, x.2⟩, fun x ↦ ⟨(x.1, x.2.1), x.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private theorem evenPrefix_count (k : ℕ) (hk : 1 ≤ k) :
    Fintype.card (Prefix (2 * k)) + Fintype.card (ClosedMeander k) =
      openTwoLowerReturnsCount k +
        ∑ x : ClosedMeander k, x.1.1.exteriorArchCount * x.1.2.exteriorArchCount := by
  let e := ((markSigma k).symm.trans (openMeanderEvenEquivMarkedClosed k hk).symm)
  let c (x : Half (2 * k)) := Fintype.card (Starts x.1.2)
  have wt := Equiv.sum_comp (evenHalfEquiv k hk).symm c
  rw [Fintype.sum_sum_type] at wt
  change (∑ x : OpenMeander (2 * k), Fintype.card (Starts x.1.2)) +
    (∑ x : OpenMeander (2 * k), Fintype.card (Starts x.1.1)) = _ at wt
  rw [← Equiv.sum_comp e (fun x ↦ Fintype.card (Starts x.1.2)),
    ← Equiv.sum_comp e (fun x ↦ Fintype.card (Starts x.1.1)),
    Fintype.sum_sigma, Fintype.sum_sigma] at wt
  change (∑ x : ClosedMeander k, ∑ p : Mark x.1.2, Fintype.card (Starts (cutOpen hk x p).1.2)) +
    (∑ x : ClosedMeander k, ∑ p : Mark x.1.2, Fintype.card (Starts (cutOpen hk x p).1.1)) = _ at wt
  rw [Fintype.card_congr (byHalf _), Fintype.card_sigma, ← wt, openTwoLowerReturnsCount]
  have one : (∑ _ : ClosedMeander k, 1) = Fintype.card (ClosedMeander k) := by simp
  rw [← one]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  have lower := Fintype.card_congr (lowerStarts hk x)
  rw [Fintype.card_sigma, Fintype.card_sum, ordered_card] at lower
  simp only [Finset.sum_add_distrib, lower, upperStarts, Finset.sum_const, Finset.card_univ,
    mark_card, nsmul_eq_mul, Nat.cast_id]
  have u := gap_card hk x.1.1
  have d := gap_card hk x.1.2
  rw [← d, Nat.add_one_sub_one, ← u]
  ring

end ReturnFold

private theorem weight_pow_double (n : ℕ) : isPowTwo (2 * n) = isPowTwo n := by
  apply Bool.eq_iff_iff.mpr
  rw [isPowTwo_iff, isPowTwo_iff]
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero => simp at hk
    | succ k => exact ⟨k, by rw [pow_succ] at hk; omega⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k + 1, by rw [pow_succ, Nat.mul_comm]⟩

/-- Odd-order reversal folds to a closed pair with one proper lower return. -/
theorem openTwoLowerReturnsCount_two_mul_add_one_mod_two (k : ℕ) :
    openTwoLowerReturnsCount (2 * k + 1) ≡
      (if k = 0 then 0 else (isPowTwo (k + 1)).toNat) [MOD 2] := by
  by_cases hz : k = 0
  · subst k; decide +kernel
  have par := ReturnFold.prefix_parity (2 * k + 1) (by omega)
  rw [Fintype.card_congr (ReturnFold.oddPrefixEquiv k), Fintype.card_sigma] at par
  have point (x : ClosedMeander (k + 1)) := gap_card (by omega : 1 ≤ k + 1) x.1.2
  have count := congrArg (fun f : ClosedMeander (k + 1) → ℕ ↦ ∑ x, f x) (funext point)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_one, ← openMeanderCount_even_eq_sum _ (by omega : 1 ≤ k + 1)] at count
  have even := card_mod_two_of_free_involution (pageSwap (k + 1)) (fun _ ↦ rfl)
    (pageSwap_no_fixed (by omega))
  have op := openMeanderCount_mod_two (2 * (k + 1))
  rw [weight_pow_double] at op
  simp only [hz, ↓reduceIte]
  unfold Nat.ModEq at *
  omega

/-- Reversal folds a mirror-paired pair of returns to a perfect prefix. -/
theorem openTwoLowerReturnsCount_two_mul_mod_two (k : ℕ) (hk : 1 ≤ k) :
    openTwoLowerReturnsCount (2 * k) ≡ openTwoLowerReturnsCount k [MOD 2] := by
  by_cases one : k = 1
  · subst k; decide +kernel
  have par := ReturnFold.prefix_parity (2 * k) (by omega)
  have count := ReturnFold.evenPrefix_count k hk
  have base := card_mod_two_of_free_involution (pageSwap k) (fun _ ↦ rfl)
    (pageSwap_no_fixed (by omega))
  let Both := { x : ClosedMeander k × Fin (2 * k) × Fin (2 * k) //
    x.1.1.1.isExteriorArch x.2.1 (x.1.1.1 x.2.1) ∧ x.1.1.2.isExteriorArch x.2.2 (x.1.1.2 x.2.2) }
  let swap (x : Both) : Both := ⟨(pageSwap k x.1.1, x.1.2.2, x.1.2.1), x.2.2, x.2.1⟩
  have even := card_mod_two_of_free_involution swap (fun _ ↦ rfl)
    (fun x eq ↦ pageSwap_no_fixed (by omega) x.1.1 (congrArg (fun y : Both ↦ y.1.1) eq))
  let e : Both ≃ (x : ClosedMeander k) × Mark x.1.1 × Mark x.1.2 :=
    ⟨fun x ↦ ⟨x.1.1, ⟨x.1.2.1, x.2.1⟩, ⟨x.1.2.2, x.2.2⟩⟩,
      fun x ↦ ⟨(x.1, x.2.1.1, x.2.2.1), x.2.1.2, x.2.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_congr e, Fintype.card_sigma] at even
  simp only [Fintype.card_prod, mark_card] at even
  unfold Nat.ModEq at *
  omega

/-- Strip the factors of two before testing the remaining odd part for a Mersenne order. -/
theorem openTwoLowerReturnsCount_mod_two (h : ℕ) (hh : 1 ≤ h) :
    openTwoLowerReturnsCount h % 2 =
      (decide (3 ≤ oddPart h) && isPowTwo (oddPart h + 1)).toNat := by
  induction h using Nat.strong_induction_on with
  | h h ih =>
    let k := h / 2
    by_cases even : h % 2 = 0
    · have eq : h = 2 * k := by dsimp [k]; omega
      have pos : 1 ≤ k := by omega
      have lt : k < h := by omega
      rw [eq, oddPart_two_mul, ← ih k lt pos]
      exact openTwoLowerReturnsCount_two_mul_mod_two k pos
    · have eq : h = 2 * k + 1 := by dsimp [k]; omega
      rw [eq, oddPart_two_mul_add_one]
      have p := openTwoLowerReturnsCount_two_mul_add_one_mod_two k
      unfold Nat.ModEq at p
      by_cases zero : k = 0
      · simpa [zero] using p
      · have ge : 3 ≤ 2 * k + 1 := by omega
        rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, weight_pow_double]
        cases b : isPowTwo (k + 1) <;> simpa [ge, b, zero] using p

/-- The even-order exterior weight follows from the paired returns and even height-one law. -/
private theorem openExteriorWeight_even_mod_four (h : ℕ) (hh : 2 ≤ h) (he : h % 2 = 0) :
    openExteriorWeight h ≡ openMeanderCount (2 * h) +
      2 * (decide (3 ≤ oddPart h) && isPowTwo (oddPart h + 1)).toNat [MOD 4] := by
  have dec := openExteriorWeight_decomposition h (by omega)
  have x := openUpperReturnPairCount_even_mod_four h hh he
  have z := openHeightOneGapCount_even_mod_four h hh he
  have r := openTwoLowerReturnsCount_mod_two h (by omega)
  have e := openMeanderCount_mod_two (2 * h)
  rw [weight_pow_double] at e
  have c := closedMeanderCount_even_mod_four (h / 2) (by omega)
  rw [show 2 * (h / 2) = h by omega] at c
  unfold Nat.ModEq at *
  cases pow : isPowTwo h <;> simp [pow] at c e <;> omega

/-- For odd orders greater than one, the remaining weight term is precisely the height-one law. -/
private theorem openExteriorWeight_odd_mod_four_iff_height (h : ℕ) (hh : 3 ≤ h) (ho : h % 2 = 1) :
    openExteriorWeight h ≡ openMeanderCount (2 * h) +
      2 * (decide (3 ≤ oddPart h) && isPowTwo (oddPart h + 1)).toNat [MOD 4] ↔
    openHeightOneGapCount h ≡ markedSemiMeanderCount h + openMeanderCount h [MOD 4] := by
  have dec := openExteriorWeight_decomposition h (by omega)
  have x := openUpperReturnPairCount_odd_mod_four h hh ho
  have r := openTwoLowerReturnsCount_mod_two h (by omega)
  have g := markedSemiMeanderCount_even h hh ho
  have c := closedMeanderCount_odd_bridge_mod_four (h / 2) (by omega)
  have o := openMeanderCount_odd (h / 2 + 1) (by omega)
  rw [show 2 * (h / 2) + 1 = h by omega] at c
  rw [show 2 * (h / 2 + 1) - 1 = h by omega] at o
  rw [← o] at c
  have pow : isPowTwo h = false := by
    apply Bool.eq_false_iff.mpr
    rintro ph
    obtain ⟨a, ha⟩ := (isPowTwo_iff _).mp ph
    cases a with
    | zero => simp at ha; omega
    | succ a => rw [pow_succ] at ha; omega
  have e := openMeanderCount_mod_two (2 * h)
  have f := openMeanderCount_mod_two h
  simp only [weight_pow_double, pow, Bool.toNat_false] at e f
  unfold Nat.ModEq at *
  omega

private abbrev Center (h : ℕ) (hh : 0 < h) := Level h ⟨h, by omega⟩

private def mirrorCenter {h : ℕ} {hh : 0 < h} (x : Center h hh) : Center h hh :=
  ⟨ClosedMeander.actReflEdge h x.1,
    (mirror_crossing x.1.1.2 _ _ (show h + h = 2 * h by omega)).trans x.2⟩

private theorem axis_mirror {h : ℕ} (hh : 0 < h) (P : NCMatching h) :
    axisPage (⟨h, by omega⟩ : Fin (2 * h)) (actReflEdge h P) = actHalfTurn h P :=
  congrArg (actRot h h) (mirror_twice P)

private theorem mirror_axis {h : ℕ} (hh : 0 < h) (P : NCMatching h) :
    actReflEdge h (axisPage (⟨h, by omega⟩ : Fin (2 * h)) P) = actHalfTurn h P := by
  apply NCMatching.ext
  funext i
  change (actHalfTurn h (actReflEdge h P) i.rev).rev = actHalfTurn h P i
  rw [actHalfTurn_apply, actHalfTurn_apply, ReflectionFold.halfTurn_rev]
  change (halfTurnPerm h (P (halfTurnPerm h i).rev.rev).rev).rev = _
  rw [Fin.rev_rev, ReflectionFold.halfTurn_rev, Fin.rev_rev]

namespace ReturnFold

private theorem double_center_height {h : ℕ} (hh : 0 < h) (P : Page h) :
    (crossing (double P) (⟨h, by omega⟩ : Fin (2 * h))).card = (partialOf P).defectCount := by
  let j : Fin (2 * h) := ⟨h, by omega⟩
  have hr (i : Fin h) : h ≤ (U i).val := by
    have := i.isLt
    change h ≤ 2 * h - (i.val + 1)
    omega
  let e : Crossing (double P) j ≃ { i : Fin h // P.partner i = i } :=
    { toFun := fun x ↦ by
        let i : Fin h := ⟨x.1.val, x.2.1⟩
        refine ⟨i, ?_⟩
        have ge : h ≤ (partner P (L i)).val := x.2.2
        rw [partnerL] at ge
        split_ifs at ge with eq
        · exact eq
        · exact False.elim ((P.partner i).isLt.not_ge ge)
      invFun := fun i ↦ ⟨L i.1, i.1.isLt, by
        change h ≤ (partner P (L i.1)).val
        rw [partnerL]
        simp only [i.2, ↓reduceIte, hr]⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← crossing_card]
  apply (Fintype.card_congr e).trans
  exact Fintype.card_subtype _

private def centerMirrorEquiv (h : ℕ) (hh : 0 < h) (ho : h % 2 = 1) :
    { x : Center h hh // mirrorCenter x = x } ≃ OpenMeander h := by
  have height (x : MirrorPair h) :
      (crossing x.1.1.2 (⟨h, by omega⟩ : Fin (2 * h))).card = 1 := by
    obtain ⟨y, rfl⟩ := (mirrorEquiv h hh).symm.surjective x
    exact (double_center_height hh (pageOf y.1.2)).trans (half_odd_counts ho y).2
  let e : { x : Center h hh // mirrorCenter x = x } ≃ MirrorPair h :=
    ⟨fun x ↦ ⟨x.1.1, congrArg Subtype.val x.2⟩,
      fun y ↦ ⟨⟨y.1, height y⟩, Subtype.ext y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact (e.trans (mirrorEquiv h hh)).trans (oddHalfEquiv h ho)

end ReturnFold

/-- Half-turn invariant closed diagrams with one lower arch crossing the central cut. -/
private def openHalfTurnHeightOneCount (h : ℕ) : ℕ :=
  if hh : 0 < h then Fintype.card { x : Center h hh // ClosedMeander.actHalfTurn h x.1 = x.1 }
  else 0

/-- The two nonempty fixed sets at the middle gap are the half-turn set and the open paths. -/
private theorem openHeightOneGapCount_odd_mod_four_reduction (h : ℕ) (hh : 3 ≤ h) (ho : h % 2 = 1) :
    openHeightOneGapCount h ≡ openHalfTurnHeightOneCount h + openMeanderCount h [MOD 4] := by
  have pos : 0 < h := by omega
  let b := @axisLevel h (⟨h, by omega⟩ : Fin (2 * h))
  let s := @mirrorCenter h pos
  have bs (x : Center h pos) : (b (s x)).1 = ClosedMeander.actHalfTurn h x.1 :=
    Subtype.ext (Prod.ext (axis_mirror pos _) (axis_mirror pos _))
  have sb (x : Center h pos) : (s (b x)).1 = ClosedMeander.actHalfTurn h x.1 :=
    Subtype.ext (Prod.ext (mirror_axis pos _) (mirror_axis pos _))
  have burn := card_mod_four_of_commuting_involutions b s
    (fun x ↦ Subtype.ext (Subtype.ext (Prod.ext (axis_page_twice _ _) (axis_page_twice _ _))))
    (fun x ↦ Subtype.ext (Subtype.ext (Prod.ext (mirror_twice _) (mirror_twice _))))
    (fun x ↦ Subtype.ext ((bs x).trans (sb x).symm)) (axisLevel_free (by omega) _)
  let e : { x : Center h pos // b (s x) = x } ≃
      { x : Center h pos // ClosedMeander.actHalfTurn h x.1 = x.1 } :=
    Equiv.subtypeEquivRight fun x ↦ (Subtype.ext_iff).trans (by rw [bs])
  rw [Fintype.card_congr e, Fintype.card_congr (ReturnFold.centerMirrorEquiv h pos ho)] at burn
  apply (height_at_center h (by omega)).trans
  simpa only [openHalfTurnHeightOneCount, pos, ↓reduceDIte, openMeanderCount,
    show h ≠ 0 by omega, ↓reduceIte, Nat.add_comm] using burn

/-- The quotient pages of an odd half-turn diagram, with the lower tip visible at the seam. -/
private def OpenSlitDiagram (m : ℕ) :=
  { x : NCDefectMatching m × NCDefectMatching m // IsOverlayConnected x.1 x.2 ∧
    ∀ a, ¬ (a < x.2.defect ∧ x.2.defect < x.2 a) }
  deriving Fintype, DecidableEq

namespace OpenDiameter

private def L {n} (i : Fin n) : Fin (2 * n) := ⟨i.val, by have := i.isLt; omega⟩
private def U {n} (i : Fin n) : Fin (2 * n) := ⟨n + i.val, by have := i.isLt; omega⟩

private theorem sides {n} (x : Fin (2 * n)) : (∃ i, x = L i) ∨ ∃ i, x = U i := by
  by_cases h : x.val < n
  · exact .inl ⟨⟨_, h⟩, rfl⟩
  · have := x.isLt
    exact .inr ⟨⟨x.val - n, by omega⟩, Fin.ext (by change x.val = n + (x.val - n); omega)⟩

private theorem ll {n} (i j : Fin n) : L i < L j ↔ i < j := Iff.rfl
private theorem uu {n} (i j : Fin n) : U i < U j ↔ i < j := Nat.add_lt_add_iff_left
private theorem lu {n} (i j : Fin n) : L i < U j := by
  change i.val < n + j.val
  have := i.isLt
  omega

private def proj {n} (x : Fin (2 * n)) : Fin n :=
  if h : x.val < n then ⟨_, h⟩ else ⟨x.val - n, by have := x.isLt; omega⟩

private theorem pl {n} (i : Fin n) : proj (L i) = i := by simp [proj, L, i.isLt]
private theorem pu {n} (i : Fin n) : proj (U i) = i := by simp [proj, U]

private theorem sl {n} (i : Fin n) : halfTurnPerm n (L i) = U i := by
  apply Fin.ext
  rw [halfTurnPerm_val]
  simp [L, U, i.isLt, Nat.add_comm]

private theorem su {n} (i : Fin n) : halfTurnPerm n (U i) = L i :=
  (sl i) ▸ halfTurnPerm_involutive n _

private def switch {n} (x i j : Fin n) : Prop :=
  i = x ∨ (i < x ∧ x < j) ∨ (j < x ∧ x < i)

private instance {n} (x i j : Fin n) : Decidable (switch x i j) := by unfold switch; infer_instance

private def partner {m} (Q : NCDefectMatching m) (u : Fin (2 * (2 * m + 1))) :=
  let i := proj u
  if (u.val < 2 * m + 1) = switch Q.defect i (Q i) then U (Q i) else L (Q i)

private theorem atL {m} (Q : NCDefectMatching m) (i : Fin (2 * m + 1)) :
    partner Q (L i) = if switch Q.defect i (Q i) then U (Q i) else L (Q i) := by
  by_cases h : switch Q.defect i (Q i) <;>
    simp [partner, pl, show (L i).val < 2 * m + 1 from i.isLt, h]

private theorem atU {m} (Q : NCDefectMatching m) (i : Fin (2 * m + 1)) :
    partner Q (U i) = if switch Q.defect i (Q i) then L (Q i) else U (Q i) := by
  have hn : ¬ (U i).val < 2 * m + 1 := by change ¬ 2 * m + 1 + i.val < 2 * m + 1; omega
  by_cases h : switch Q.defect i (Q i) <;> simp [partner, pu, hn, h]

private theorem sameL {n} (i j : Fin n) : L i = L j ↔ i = j :=
  ⟨fun e ↦ (pl i).symm.trans ((congrArg proj e).trans (pl j)), congrArg L⟩
private theorem sameU {n} (i j : Fin n) : U i = U j ↔ i = j :=
  ⟨fun e ↦ (pu i).symm.trans ((congrArg proj e).trans (pu j)), congrArg U⟩

private theorem lift_nc {m} (Q : NCDefectMatching m) (a b c d : Fin (2 * (2 * m + 1)))
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hac : partner Q a = c) (hbd : partner Q b = d) :
    False := by
  have sLL (i j) : partner Q (L i) = L j ↔ Q i = j ∧ ¬ switch Q.defect i j := by
    by_cases h : switch Q.defect i (Q i) <;> simp [atL, h, (lu _ _).ne', sameL] <;> grind
  have sLU (i j) : partner Q (L i) = U j ↔ Q i = j ∧ switch Q.defect i j := by
    by_cases h : switch Q.defect i (Q i) <;> simp [atL, h, (lu _ _).ne, sameU] <;> grind
  have sUU (i j) : partner Q (U i) = U j ↔ Q i = j ∧ ¬ switch Q.defect i j := by
    by_cases h : switch Q.defect i (Q i) <;> simp [atU, h, (lu _ _).ne, sameU] <;> grind
  have back {i j} (h : Q i = j) : Q j = i := h ▸ Q.involutive i
  rcases sides a with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases sides b with ⟨b, rfl⟩ | ⟨b, rfl⟩ <;>
    rcases sides c with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;>
    rcases sides d with ⟨d, rfl⟩ | ⟨d, rfl⟩ <;>
    simp only [ll, uu, (lu _ _).not_gt, sLL, sLU, sUU, switch] at *
  all_goals
    have ban {i j k l} (ik : Q i = k) (jl : Q j = l) : ¬ (i < j ∧ j < k ∧ k < l) :=
      fun h ↦ Q.noncrossing _ _ _ _ h.1 h.2.1 h.2.2 ik jl
    have ac := hac.1
    have bd := hbd.1
    have ca := back ac
    have db := back bd
    have := ban ac bd
    have := ban ac db
    have := ban ca bd
    have := ban ca db
    have := ban bd ac
    have := ban bd ca
    have := ban db ac
    have := ban db ca
    have fixed := (Q.fixed_iff Q.defect).mpr rfl
    grind only

private def liftPage {m} (Q : NCDefectMatching m) : NCMatching (2 * m + 1) where
  toFun := partner Q
  involutive := by
    intro x
    have eq {i} : Q i = Q.defect ↔ i = Q.defect := by
      rw [← (Q.fixed_iff _).mpr (rfl : Q.defect = Q.defect), Q.involutive.injective.eq_iff]
      rw [(Q.fixed_iff _).mpr rfl]
    have symm (i) : switch Q.defect (Q i) i ↔ switch Q.defect i (Q i) := by
      simp only [switch, eq]
      tauto
    rcases sides x with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> by_cases h : switch Q.defect i (Q i) <;>
      simp only [atL, atU, h, ↓reduceIte, symm, Q.involutive i]
  no_fixed := by
    intro x
    rcases sides x with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp only [atL, atU] <;> split_ifs with h
    · exact (lu _ _).ne'
    · exact fun e ↦ h (.inl ((Q.fixed_iff _).mp ((sameL _ _).mp e)))
    · exact (lu _ _).ne
    · exact fun e ↦ h (.inl ((Q.fixed_iff _).mp ((sameU _ _).mp e)))
  noncrossing := lift_nc Q

private theorem lift_comm {m} (Q : NCDefectMatching m) :
    Function.Commute (halfTurnPerm _) (liftPage Q).toFun := by
  intro x
  change halfTurnPerm _ (partner Q x) = partner Q (halfTurnPerm _ x)
  rcases sides x with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> by_cases h : switch Q.defect i (Q i) <;>
    simp [sl, su, atL, atU, h]

private theorem lift_proj {m} (Q : NCDefectMatching m) (x) :
    proj (liftPage Q x) = Q (proj x) := by
  change proj (partner Q x) = _
  rcases sides x with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> by_cases h : switch Q.defect i (Q i) <;>
    simp [atL, atU, pl, pu, h]

private theorem unique_lift {m} (P : NCMatching (2 * m + 1)) (Q : NCDefectMatching m)
    (comm : Function.Commute (halfTurnPerm _) P.toFun) (hp : ∀ i, proj (P (L i)) = Q i) :
    liftPage Q = P := by
  let x := Q.defect
  have fixed : Q x = x := (Q.fixed_iff x).mpr rfl
  have diam : P (L x) = U x := by
    rcases sides (P (L x)) with ⟨j, e⟩ | ⟨j, e⟩
    · have eqn := (pl j).symm.trans ((congrArg proj e).symm.trans ((hp x).trans fixed))
      exact False.elim (P.no_fixed _ (e.trans (congrArg L eqn)))
    · have eqn := (pu j).symm.trans ((congrArg proj e).symm.trans ((hp x).trans fixed))
      exact e.trans (congrArg U eqn)
  have left (i) : partner Q (L i) = P (L i) := by
    rcases sides (P (L i)) with ⟨j, e⟩ | ⟨j, e⟩
    · have eqn : Q i = j := (hp i).symm.trans ((congrArg proj e).trans (pl j))
      have stay {u v : Fin (2 * m + 1)} (edge : P (L u) = L v) (hu : u < x) (hv : x < v) :
          False := P.noncrossing _ _ _ _ hu hv (lu _ _) edge diam
      have no : ¬ switch x i j := by
        rintro (rfl | ⟨lt, gt⟩ | ⟨lt, gt⟩)
        · exact (lu _ _).ne (e.symm.trans diam)
        · exact stay e lt gt
        · exact stay (e ▸ P.involutive _) lt gt
      simpa only [atL, eqn, show ¬ switch Q.defect i j from no, ↓reduceIte] using e.symm
    · have eqn : Q i = j := (hp i).symm.trans ((congrArg proj e).trans (pu j))
      have no1 (h : x < i) (k : x < j) : False :=
        P.noncrossing _ _ _ _ h (lu _ _) ((uu _ _).mpr k) diam e
      have no2 (h : i < x) (k : j < x) : False :=
        P.noncrossing _ _ _ _ h (lu _ _) ((uu _ _).mpr k) e diam
      have ne (hj : j = x) : i = x :=
        Q.involutive.injective ((eqn.trans hj).trans fixed.symm)
      have sw : switch x i j := by unfold switch; grind
      simpa only [atL, eqn, show switch Q.defect i j from sw, ↓reduceIte] using e.symm
  apply NCMatching.ext
  funext u
  rcases sides u with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact left i
  · rw [← sl]
    exact ((lift_comm Q (L i)).symm.trans (congrArg _ (left i))).trans (comm (L i))

private theorem diameter_equiv_bijective (m : ℕ) :
    Function.Bijective (fun Q : NCDefectMatching m ↦
      (⟨liftPage Q, lift_comm Q⟩ :
        { P : NCMatching (2 * m + 1) // Function.Commute (halfTurnPerm _) P.toFun })) := by
  constructor
  · intro Q D eqn
    have same (i) : Q i = D i := by
      have h := congrArg (fun w : { P : NCMatching (2 * m + 1) //
        Function.Commute (halfTurnPerm _) P.toFun } ↦ proj (w.1 (L i))) eqn
      simpa only [lift_proj, pl] using h
    apply NCDefectMatching.ext (funext same)
    exact (D.fixed_iff _).mp ((same _).symm.trans ((Q.fixed_iff _).mpr rfl))
  · rintro ⟨P, comm⟩
    let n := 2 * m + 1
    let q (i : Fin n) := proj (P (L i))
    have other (i) : P (U i) = halfTurnPerm n (P (L i)) := (sl i) ▸ (comm (L i)).symm
    have map (i) : proj (P (U i)) = q i := by
      rw [other]
      change _ = proj (P (L i))
      rcases sides (P (L i)) with ⟨j, e⟩ | ⟨j, e⟩ <;> simp [e, sl, su, pl, pu]
    have projP (u) : proj (P u) = q (proj u) := by
      rcases sides u with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · rw [pl]
      · rw [pu, map]
    have inv : Function.Involutive q := fun i ↦ (projP (P (L i))).symm.trans
      ((congrArg proj (P.involutive _)).trans (pl _))
    have ex : ∃ i, q i = i := by
      by_contra! h
      have cnt := card_mod_two_of_free_involution q inv h
      rw [Fintype.card_fin] at cnt
      dsimp [n] at cnt
      omega
    obtain ⟨x, hx⟩ := ex
    have alternatives (i) : P (L i) = L (q i) ∨ P (L i) = U (q i) := by
      rcases sides (P (L i)) with ⟨j, e⟩ | ⟨j, e⟩
      · exact .inl (e.trans (congrArg L ((pl j).symm.trans (congrArg proj e).symm)))
      · exact .inr (e.trans (congrArg U ((pu j).symm.trans (congrArg proj e).symm)))
    have diam {i} (h : q i = i) : P (L i) = U i := by
      have e := alternatives i
      rw [h] at e
      exact e.resolve_left (P.no_fixed _)
    have uniq {i j : Fin n} (h : q i = i) (k : q j = j) : i = j := by
      have forbid {i j : Fin n} (lt : i < j) (a : q i = i) (b : q j = j) : False :=
        P.noncrossing _ _ _ _ lt (lu _ _) ((uu _ _).mpr lt) (diam a) (diam b)
      rcases lt_trichotomy i j with lt | e | gt
      · exact False.elim (forbid lt h k)
      · exact e
      · exact False.elim (forbid gt k h)
    let Q : NCDefectMatching m :=
      ⟨q, x, inv, fun i ↦ ⟨fun hi ↦ uniq hi hx, fun e ↦ e ▸ hx⟩, by
        intro a b c d ab bc cd ac bd
        have ha := alternatives a
        have hb := alternatives b
        rw [ac] at ha
        rw [bd] at hb
        rcases ha with ha | ha <;> rcases hb with hb | hb
        · exact P.noncrossing _ _ _ _ ab bc cd ha hb
        · exact P.noncrossing _ _ _ _ ab bc (lu _ _) ha hb
        · exact P.noncrossing _ _ _ _ (lu _ _) ((uu _ _).mpr bc) ((uu _ _).mpr cd) ha
            (by rw [other, hb, sl])
        · exact P.noncrossing _ _ _ _ ab (lu _ _) ((uu _ _).mpr cd) ha hb⟩
    exact ⟨Q, Subtype.ext (unique_lift P Q comm (fun _ ↦ rfl))⟩

private theorem connected_pair {m : ℕ} (P Q : NCDefectMatching m) :
    IsOverlayConnected (liftPage P) (liftPage Q) ↔ IsOverlayConnected P Q := by
  apply isOverlayConnected_cover_iff (liftPage P).involutive (liftPage Q).involutive
    P.involutive Q.involutive proj (fun i ↦ ⟨_, pl i⟩) (lift_proj P) (lift_proj Q) (L Q.defect)
  intro y hy
  rcases sides y with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp only [pl, pu] at hy <;> subst i
  · exact .refl
  · exact .single (.inr (by
      change U _ = partner Q _
      simp [atL, switch, (Q.fixed_iff _).mpr rfl]))

private theorem one_crossing {m : ℕ} (Q : NCDefectMatching m) :
    (crossing (liftPage Q) (⟨2 * m + 1, by omega⟩ : Fin (2 * (2 * m + 1)))).card = 1 ↔
      ∀ a, ¬ (a < Q.defect ∧ Q.defect < Q a) := by
  let n := 2 * m + 1
  let j : Fin (2 * n) := ⟨n, by dsimp [n]; omega⟩
  let s := crossing (liftPage Q) j
  have mem (i : Fin n) : L i ∈ s ↔ switch Q.defect i (Q i) := by
    simp only [s, crossing, Finset.mem_filter, Finset.mem_univ, true_and]
    change i.val < n ∧ n ≤ (partner Q (L i)).val ↔ _
    rw [atL]
    split_ifs with sw
    · exact iff_of_true ⟨i.isLt, Nat.le_add_right _ _⟩ sw
    · exact iff_of_false (fun he ↦ (Q i).isLt.not_ge he.2) sw
  have diam := (mem Q.defect).mpr (Or.inl rfl)
  change s.card = 1 ↔ _
  constructor
  · intro one a cov
    obtain ⟨p, eq⟩ := Finset.card_eq_one.mp one
    have edge := (mem a).mpr (Or.inr (Or.inl cov))
    rw [eq, Finset.mem_singleton] at diam edge
    exact cov.1.ne ((sameL _ _).mp (edge.trans diam.symm))
  · intro ext
    apply Finset.card_eq_one.mpr
    refine ⟨L Q.defect, Finset.ext fun i ↦ ?_⟩
    rw [Finset.mem_singleton]
    constructor
    · intro hi
      have lower : i.val < n := (Finset.mem_filter.mp hi).2.1
      let a : Fin n := ⟨i.val, lower⟩
      have ha : i = L a := rfl
      have sw := (mem a).mp (ha ▸ hi)
      have eq : a = Q.defect := by
        rcases sw with eq | lt | gt
        · exact eq
        · exact False.elim (ext a lt)
        · exact False.elim (ext (Q a) ⟨gt.1, (Q.involutive a).symm ▸ gt.2⟩)
      exact ha.trans (congrArg L eq)
    · rintro rfl
      exact diam

private theorem fixed_iff_commute {n : ℕ} (P : NCMatching n) :
    actHalfTurn n P = P ↔ Function.Commute (halfTurnPerm n) P.toFun := by
  constructor
  · intro he i
    have eq := congrArg (fun M : NCMatching n ↦ M (halfTurnPerm n i)) he
    rw [actHalfTurn_apply, halfTurnPerm_involutive n i] at eq
    exact eq
  · intro comm
    exact NCMatching.ext (funext fun i ↦ (actHalfTurn_apply n P i).trans
      ((comm _).trans (congrArg P.toFun (halfTurnPerm_involutive _ _))))

private noncomputable def quotientEquiv (m : ℕ) :
    OpenSlitDiagram m ≃ { x : Center (2 * m + 1) (by omega) //
      ClosedMeander.actHalfTurn _ x.1 = x.1 } := by
  let n := 2 * m + 1
  let j : Fin (2 * n) := ⟨n, by dsimp [n]; omega⟩
  let fixed := {P : NCMatching n // Function.Commute (halfTurnPerm n) P.toFun}
  let e : NCDefectMatching m ≃ fixed := Equiv.ofBijective _ (diameter_equiv_bijective m)
  let target := { x : fixed × fixed // IsOverlayConnected x.1.1 x.2.1 ∧
    (crossing x.2.1 j).card = 1 }
  let lift : OpenSlitDiagram m ≃ target := (e.prodCongr e).subtypeEquiv (fun x ↦
    ((connected_pair x.1 x.2).and (one_crossing x.2)).symm)
  apply lift.trans
  exact
    { toFun := fun x ↦ ⟨⟨⟨(x.1.1.1, x.1.2.1), x.2.1⟩, x.2.2⟩, Subtype.ext
        (Prod.ext ((fixed_iff_commute _).mpr x.1.1.2) ((fixed_iff_commute _).mpr x.1.2.2))⟩
      invFun := fun x ↦ ⟨(⟨x.1.1.1.1, (fixed_iff_commute _).mp
        (congrArg (fun y : ClosedMeander n ↦ y.1.1) x.2)⟩, ⟨x.1.1.1.2, (fixed_iff_commute _).mp
        (congrArg (fun y : ClosedMeander n ↦ y.1.2) x.2)⟩), x.1.1.2, x.1.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

end OpenDiameter

/-- Quotienting both pages by the half-turn sends the lower crossing to the exposed tip. -/
private theorem openHalfTurnHeightOneCount_eq_slit (m : ℕ) :
    openHalfTurnHeightOneCount (2 * m + 1) = Fintype.card (OpenSlitDiagram m) := by
  simpa only [openHalfTurnHeightOneCount, show 0 < 2 * m + 1 by omega, ↓reduceDIte] using
    (Fintype.card_congr (OpenDiameter.quotientEquiv m)).symm

/-! ## Colors of slit faces

A face coloring is constant when one follows a chord and advances to the next gap.
Record the color at the seam and the change at every left endpoint. These data
determine the coloring for any involution. All assignments occur exactly when
the chords are noncrossing.
-/

namespace Slit

private abbrev Color := ZMod 2

private abbrev Coloring {n : ℕ} (P : Fin n → Fin n) :=
  { f : Fin n → Color // ∀ i, f (finRotate n (P i)) = f i }

private abbrev Arch {n : ℕ} (P : Fin n → Fin n) := { a : Fin n // a < P a }

private def Noncross {n : ℕ} (P : Fin n → Fin n) :=
  ∀ a b c d, a < b → b < c → c < d → P a = c → P b ≠ d

private def changeAt {n : ℕ} (f : Fin n → Color) (i : Fin n) := f (finRotate n i) - f i

private theorem color_ext {n : ℕ} [NeZero n] {f g : Fin n → Color} (base : f 0 = g 0)
    (diff : ∀ i, changeAt f i = changeAt g i) : f = g := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  funext i
  induction i using Fin.induction with
  | zero => exact base
  | succ i ih =>
    have eq := diff i.castSucc
    have rot : finRotate (n + 1) i.castSucc = i.succ := by
      apply Fin.ext
      exact coe_finRotate_of_ne_last (Fin.castSucc_ne_last i)
    simp only [changeAt, rot, ih, sub_left_inj] at eq
    exact eq

private def record {n : ℕ} [NeZero n] (P : Fin n → Fin n) (f : Coloring P) :
    Color × (Arch P → Color) := (f.1 0, fun a ↦ changeAt f.1 a.1)

private theorem diff_mate {n : ℕ} {P : Fin n → Fin n} (hi : Function.Involutive P)
    (f : Coloring P) (i : Fin n) : changeAt f.1 (P i) = -changeAt f.1 i := by
  have eq := f.2 (P i)
  rw [hi] at eq
  simp only [changeAt, f.2 i, eq, neg_sub]

private theorem record_injective {n : ℕ} [NeZero n] {P : Fin n → Fin n}
    (hi : Function.Involutive P) : Function.Injective (record P) := by
  intro f g same
  apply Subtype.ext
  apply color_ext (congrArg Prod.fst same)
  intro i
  have atArch (a : Arch P) := congrArg (fun x : Color × (Arch P → Color) ↦ x.2 a) same
  rcases lt_trichotomy i (P i) with lt | eq | gt
  · exact atArch ⟨i, lt⟩
  · have F := f.2 i
    have G := g.2 i
    simp only [← eq] at F G
    simp only [changeAt, F, G, sub_self]
  · have lt : P i < P (P i) := (hi i).symm ▸ gt
    have e : changeAt f.1 (P i) = changeAt g.1 (P i) := atArch ⟨_, lt⟩
    simpa only [diff_mate hi, neg_inj] using e

private def under {n : ℕ} (a b j : Fin n) := a < j ∧ j ≤ b

private instance {n : ℕ} (a b j : Fin n) : Decidable (under a b j) :=
  inferInstanceAs (Decidable (_ ∧ _))

private theorem under_next {n : ℕ} (a b i : Fin n) :
    under a b (finRotate n i) ↔ a ≤ i ∧ i < b := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    simp only [under, Fin.lt_def, Fin.le_def, coe_finRotate]
    split_ifs with eq
    · subst i
      simp only [Fin.val_last]; omega
    · omega

private theorem preserve_under {n : ℕ} {P : Fin n → Fin n} (hi : Function.Involutive P)
    (nc : Noncross P) (a : Arch P) (i : Fin n) :
    under a.1 (P a.1) (finRotate n (P i)) ↔ under a.1 (P a.1) i := by
  rw [under_next]
  have ban (b c : Fin n) : ¬ (b < c ∧ c < P b ∧ P b < P c) :=
    fun v ↦ nc _ _ _ _ v.1 v.2.1 v.2.2 rfl rfl
  have v := a.2
  have ac := hi a.1
  have ii := hi i
  have inj := hi.injective
  dsimp only [under]
  grind [ban a.1 i, ban i a.1, ban a.1 (P i), ban (P i) a.1]

private def paint {n : ℕ} (P : Fin n → Fin n) (v : Color × (Arch P → Color)) (j : Fin n) :=
  v.1 + ∑ a : Arch P, if under a.1 (P a.1) j then v.2 a else 0

private theorem paint_zero {n : ℕ} [NeZero n] (P : Fin n → Fin n) (v : Color × (Arch P → Color)) :
    paint P v 0 = v.1 := by simp [paint, under]

private theorem paint_change {n : ℕ} {P : Fin n → Fin n} (hi : Function.Involutive P)
    (v : Color × (Arch P → Color)) (i : Fin n) :
    changeAt (paint P v) i = (if h : i < P i then v.2 ⟨i, h⟩ else 0) -
      (if h : P i < i then v.2 ⟨P i, by rwa [hi]⟩ else 0) := by
  have term (a : Arch P) :
      (if under a.1 (P a.1) (finRotate n i) then v.2 a else 0) -
      (if under a.1 (P a.1) i then v.2 a else 0) =
      (if a.1 = i then v.2 a else 0) - (if a.1 = P i then v.2 a else 0) := by
    have va := a.2
    have ij := hi i
    have aa := hi a.1
    simp only [under_next]
    simp only [under]
    split_ifs <;> grind
  have atSite (i : Fin n) : (∑ a : Arch P, if a.1 = i then v.2 a else 0) =
      if h : i < P i then v.2 ⟨i, h⟩ else 0 := by
    split_ifs with lt
    · let b : Arch P := ⟨i, lt⟩
      simpa only [← show b.1 = i from rfl, ← Subtype.ext_iff, Finset.mem_univ, ↓reduceIte] using
        (Finset.sum_ite_eq' (Finset.univ : Finset (Arch P)) b v.2)
    · have ne (a : Arch P) : a.1 ≠ i := fun e ↦ lt (e ▸ a.2)
      simp [ne]
  simp only [changeAt, paint, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, term]
  rw [Finset.sum_sub_distrib, atSite, atSite]
  split_ifs <;> grind [hi i]

private theorem coloring_max {n : ℕ} [NeZero n] {P : Fin n → Fin n} (hi : Function.Involutive P) :
    Fintype.card (Coloring P) = Fintype.card (Color × (Arch P → Color)) ↔ Noncross P := by
  constructor
  · intro card
    have onto := (Fintype.bijective_iff_injective_and_card (f := record P)).mpr
      ⟨record_injective hi, card⟩ |>.surjective
    intro a b c d ab bc cd ac bd
    let A : Arch P := ⟨a, ac ▸ ab.trans bc⟩
    let v : Color × (Arch P → Color) := (0, fun u ↦ if u = A then 1 else 0)
    obtain ⟨f, eq⟩ := onto v
    have same : f.1 = paint P v := by
      apply color_ext ((congrArg Prod.fst eq).trans (paint_zero P v).symm)
      intro i
      rw [paint_change hi]
      have value (u : Arch P) : changeAt f.1 u.1 = v.2 u :=
        congrArg (fun w : Color × (Arch P → Color) ↦ w.2 u) eq
      rcases lt_trichotomy i (P i) with lt | fix | gt
      · simpa only [lt, lt.not_gt, ↓reduceDIte, sub_zero] using value ⟨i, lt⟩
      · have step := f.2 i
        rw [← fix] at step
        simp only [← fix, lt_irrefl, ↓reduceDIte, changeAt, step, sub_self]
      · have val := value ⟨P i, (hi i).symm ▸ gt⟩
        change changeAt f.1 (P i) = _ at val
        rw [diff_mate hi] at val
        simpa only [gt, gt.not_gt, ↓reduceDIte, zero_sub] using neg_eq_iff_eq_neg.mp val
    have single (j : Fin n) : paint P v j = if under a c j then 1 else 0 := by
      simp only [paint, v, zero_add]
      rw [Finset.sum_eq_single A]
      · simp only [A, ac, ↓reduceIte]
      · intro u _ ne; simp [ne]
      · simp
    have bad := f.2 b
    rw [same, bd, single, single] at bad
    have yes : under a c b := ⟨ab, bc.le⟩
    have no : ¬ under a c (finRotate n d) := fun u ↦ cd.not_gt ((under_next _ _ _).mp u).2
    simp only [no, yes, ↓reduceIte, zero_ne_one] at bad
  · intro nc
    apply (Fintype.bijective_iff_injective_and_card (f := record P)).mp _ |>.2
    refine ⟨record_injective hi, fun v ↦ ?_⟩
    let f : Coloring P := ⟨paint P v, fun i ↦ by simp only [paint, preserve_under hi nc]⟩
    refine ⟨f, Prod.ext (paint_zero _ _) (funext fun a ↦ ?_)⟩
    change changeAt (paint P v) a.1 = _
    simp only [paint_change hi, a.2, a.2.not_gt, ↓reduceDIte, sub_zero]

private abbrev Cycle {n : ℕ} (r : Equiv.Perm (Fin n)) :=
  r.IsCycleOn (↑(Finset.univ : Finset (Fin n)) : Set (Fin n))

private noncomputable def numberCycle {n : ℕ} (r : Equiv.Perm (Fin n)) (cy : Cycle r) (z : Fin n) :
    Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun i : Fin n ↦ (r ^ i.val) z)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      intro i j eq
      have e := (cy.pow_apply_eq_pow_apply (Finset.mem_univ z)).mp eq
      simp only [Finset.card_univ, Fintype.card_fin, Nat.ModEq, Nat.mod_eq_of_lt i.isLt,
        Nat.mod_eq_of_lt j.isLt] at e
      exact Fin.ext e, rfl⟩)

private theorem number_zero {n : ℕ} [NeZero n] (r : Equiv.Perm (Fin n)) (cy : Cycle r) (z : Fin n) :
    numberCycle r cy z 0 = z := by change (r ^ 0) z = z; simp

private theorem number_next {n : ℕ} (r : Equiv.Perm (Fin n)) (cy : Cycle r) (z i : Fin n) :
    numberCycle r cy z (finRotate n i) = r (numberCycle r cy z i) := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    change (r ^ (finRotate (n + 1) i).val) z = r ((r ^ i.val) z)
    rw [← Equiv.Perm.mul_apply, ← pow_succ', coe_finRotate]
    split_ifs with eq
    · subst i
      simpa only [pow_zero, Equiv.Perm.one_apply, Fin.val_last, Finset.card_univ,
        Fintype.card_fin] using (cy.pow_card_apply (Finset.mem_univ z)).symm
    · rfl

private theorem eq_by_rotation {n : ℕ} [NeZero n] {α : Type*} {f g : Fin n → α}
    (base : f 0 = g 0) (step : ∀ i, f i = g i → f (finRotate n i) = g (finRotate n i)) : f = g := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  funext i
  induction i using Fin.induction with
  | zero => exact base
  | succ i ih =>
    have e : finRotate (n + 1) i.castSucc = i.succ :=
      Fin.ext (coe_finRotate_of_ne_last (Fin.castSucc_ne_last i))
    exact e ▸ step i.castSucc ih

private theorem neg_next {n : ℕ} (i : Fin n) : -(finRotate n i) = i.rev := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    apply Fin.ext
    rw [Fin.val_neg', coe_finRotate, Fin.val_rev]
    split_ifs with eq
    · subst i; simp
    · rw [Nat.mod_eq_of_lt (by have := i.isLt; omega)]

private theorem next_rev {n : ℕ} (i : Fin n) : finRotate n i.rev = -i := by
  have e := neg_next i.rev
  rw [Fin.rev_rev] at e
  exact neg_eq_iff_eq_neg.mp e

private theorem neg_val {n : ℕ} (i : Fin n) : (-i).val = if i.val = 0 then 0 else n - i.val := by
  rw [Fin.val_neg']
  split_ifs with eq
  · simp [eq]
  · exact Nat.mod_eq_of_lt (by have := i.isLt; omega)

private def asPerm {α : Type*} (f : α → α) (hi : Function.Involutive f) : Equiv.Perm α :=
  ⟨f, f, hi, hi⟩

private theorem pair_cycle {n : ℕ} (P Q : Fin n → Fin n) (hp : Function.Involutive P)
    (hq : Function.Involutive Q) (conn : IsOverlayConnected P Q) (z : Fin n) (hz : Q z = z) :
    Cycle (asPerm Q hq * asPerm P hp) := by
  let r := asPerm Q hq * asPerm P hp
  have both (x : Fin n) : r.SameCycle z x ∧ r.SameCycle z (Q x) := by
    induction conn z x with
    | refl => simp only [hz, Equiv.Perm.SameCycle.refl, and_self]
    | @tail i j _ edge ih =>
      rcases edge with rfl | rfl
      · have a := ih.2.symm_apply_right (f := r)
        change r.SameCycle z (P (Q (Q i))) at a
        exact ⟨hq i ▸ a, ih.1.apply_right⟩
      · simpa only [hq _] using ih.symm
  exact ⟨r.bijOn (fun _ ↦ by simp), fun a _ b _ ↦ (both a).1.symm.trans (both b).1⟩

/-! ## Numbering the two banks of the slit

Number the road crossings by powers of the lower partner composed with the upper partner,
starting at the lower defect. In this numbering the lower mate is negation and the upper
mate is order reversal. Crossing `i` has an outgoing copy at site `2 * i` and an incoming
copy at its mirror. Each river interval joins an outgoing copy to the next incoming copy.
-/

private abbrev road {m : ℕ} (x : OpenSlitDiagram m) :=
  asPerm x.1.2 x.1.2.involutive * asPerm x.1.1 x.1.1.involutive

private noncomputable def roadOrder {m : ℕ} (x : OpenSlitDiagram m) :
    Equiv.Perm (Fin (2 * m + 1)) :=
  numberCycle (road x) (pair_cycle _ _ _ _ x.2.1 x.1.2.defect ((x.1.2.fixed_iff _).mpr rfl))
    x.1.2.defect

private theorem road_lower {m : ℕ} (x : OpenSlitDiagram m) (i : Fin (2 * m + 1)) :
    x.1.2 (roadOrder x i) = roadOrder x (-i) := by
  let e := roadOrder x
  have next (j) : e (finRotate _ j) = (road x) (e j) := number_next _ _ _ _
  have zero : e 0 = x.1.2.defect := number_zero _ _ _
  apply congrFun (eq_by_rotation (f := fun i ↦ x.1.2 (e i)) (g := fun i ↦ e (-i)) ?_ ?_) i
  · simp only [neg_zero, zero, (x.1.2.fixed_iff _).mpr rfl]
  · intro j ih
    rw [next, neg_next]
    change x.1.2 (x.1.2 (x.1.1 (e j))) = _
    rw [x.1.2.involutive]
    have a := next j.rev
    rw [next_rev, ← ih] at a
    change x.1.2 (e j) = x.1.2 (x.1.1 (e j.rev)) at a
    have b := x.1.2.involutive.injective a
    exact (congrArg x.1.1.toFun b).trans (x.1.1.involutive _)

private theorem road_upper {m : ℕ} (x : OpenSlitDiagram m) (i : Fin (2 * m + 1)) :
    x.1.1 (roadOrder x i) = roadOrder x i.rev := by
  have a := road_lower x (finRotate _ i)
  rw [neg_next] at a
  have next : roadOrder x (finRotate _ i) = road x (roadOrder x i) := number_next _ _ _ _
  rw [next] at a
  change x.1.2 (x.1.2 (x.1.1 _)) = _ at a
  rwa [x.1.2.involutive] at a

private def out {n : ℕ} (i : Fin n) : Fin (2 * n) := ⟨2 * i.val, by have := i.isLt; omega⟩

private def inn {n : ℕ} (i : Fin n) : Fin (2 * n) := (out i).rev

private def banks (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) where
  toFun := Sum.elim out inn
  invFun i := if i.val % 2 = 0 then .inl ⟨i.val / 2, by have := i.isLt; omega⟩
    else .inr ⟨i.rev.val / 2, by have := i.rev.isLt; omega⟩
  left_inv := by
    rintro (i | i)
    · simp [out]
    · simp only [Sum.elim_inr, inn, Fin.val_rev, out, Fin.rev_rev]
      have := i.isLt
      split_ifs <;> first | omega | congr 2; omega
  right_inv i := by
    have := i.isLt
    dsimp only
    split_ifs <;> apply Fin.ext <;> dsimp [out, inn, Fin.rev] <;> omega

private theorem next_out {n : ℕ} (i : Fin n) : finRotate _ (out i) = inn i.rev := by
  apply Fin.ext
  have : NeZero (2 * n) := (out i).neZero
  rw [finRotate_apply, Fin.val_add]
  change (_ + 1 % (2 * n)) % _ = _
  rw [Nat.add_mod_mod]
  have := i.isLt
  dsimp [out, inn, Fin.rev]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private theorem next_in {n : ℕ} (i : Fin n) : finRotate _ (inn i) = out (-i) := by
  apply Fin.ext
  have : NeZero (2 * n) := (out i).neZero
  rw [finRotate_apply, Fin.val_add]
  change (_ + 1 % (2 * n)) % _ = _
  rw [Nat.add_mod_mod]
  change (2 * n - (2 * i.val + 1) + 1) % _ = 2 * (-i).val
  rw [neg_val]
  have := i.isLt
  split_ifs with eq
  · simp [eq, show 2 * n - 1 + 1 = 2 * n by omega]
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

private def river {n : ℕ} (e : Equiv.Perm (Fin n)) := (e.trans (finRotate n)).trans e.symm

private def dual {n : ℕ} (e : Equiv.Perm (Fin n)) :=
  let r := river e
  (((banks n).symm.trans (Equiv.sumComm _ _)).trans
    (Equiv.sumCongr r.symm r)).trans (banks n)

private theorem dual_out {n : ℕ} (e : Equiv.Perm (Fin n)) (i : Fin n) :
    dual e (out i) = inn (river e i) := by
  change (banks n) _ = (banks n) (.inr _)
  rw [show out i = banks n (.inl i) from rfl]
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

private theorem dual_in {n : ℕ} (e : Equiv.Perm (Fin n)) (i : Fin n) :
    dual e (inn i) = out ((river e).symm i) := by
  change (banks n) _ = (banks n) (.inl _)
  rw [show inn i = banks n (.inr i) from rfl]
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

private theorem dual_inv {n : ℕ} (e : Equiv.Perm (Fin n)) : Function.Involutive (dual e) := by
  intro i
  obtain ⟨a | a, rfl⟩ := (banks n).surjective i
  · change dual e (dual e (out a)) = _
    rw [dual_out, dual_in, Equiv.symm_apply_apply]; rfl
  · change dual e (dual e (inn a)) = _
    rw [dual_in, dual_out, Equiv.apply_symm_apply]; rfl

private def lower {n : ℕ} (e : Equiv.Perm (Fin n)) (i : Fin n) := e (-e.symm i)
private def upper {n : ℕ} (e : Equiv.Perm (Fin n)) (i : Fin n) := e (e.symm i).rev

private theorem lo_inv {n : ℕ} (e : Equiv.Perm (Fin n)) : Function.Involutive (lower e) := by
  intro i; simp [lower]

private theorem up_inv {n : ℕ} (e : Equiv.Perm (Fin n)) : Function.Involutive (upper e) := by
  intro i; simp [upper]

-- A coloring on the slit restricts to one coloring in each original disk.
-- At an outgoing copy the lower gap follows the crossing in river order.
-- At an incoming copy the upper gap precedes it.
private def splitColor {n : ℕ} (e : Equiv.Perm (Fin n)) (f : Coloring (dual e)) :
    Coloring (lower e) × Coloring (upper e) := by
  let g (i : Fin n) := f.1 (out (e.symm ((finRotate n).symm i)))
  let u (i : Fin n) := f.1 (inn (e.symm i))
  have lo (i : Fin n) : g (finRotate n (lower e i)) = g i := by
    let k := e.symm ((finRotate n).symm i)
    have h := f.2 (out k)
    rw [dual_out, next_in] at h
    simpa only [g, lower, k, river, Equiv.trans_apply, Equiv.apply_symm_apply,
      Equiv.symm_apply_apply] using h
  have up (i : Fin n) : u (finRotate n (upper e i)) = u i := by
    let k := e.symm (finRotate n (upper e i))
    have h := f.2 (inn k)
    rw [dual_in, next_out] at h
    simpa only [u, k, upper, river, Equiv.symm_trans_apply, Equiv.symm_symm,
      Equiv.symm_apply_apply, Equiv.apply_symm_apply, Fin.rev_rev] using h.symm
  exact (⟨g, lo⟩, ⟨u, up⟩)

private def joinColor {n : ℕ} (e : Equiv.Perm (Fin n))
    (v : Coloring (lower e) × Coloring (upper e)) :
    Coloring (dual e) := by
  let f (i : Fin (2 * n)) := ((banks n).symm i).elim
    (fun k ↦ v.1.1 (finRotate _ (e k))) (fun k ↦ v.2.1 (e k))
  have outF (i) : f (out i) = v.1.1 (finRotate n (e i)) :=
    congrArg _ ((banks n).symm_apply_apply (.inl i))
  have inF (i) : f (inn i) = v.2.1 (e i) :=
    congrArg _ ((banks n).symm_apply_apply (.inr i))
  refine ⟨f, fun i ↦ ?_⟩
  obtain ⟨k | k, rfl⟩ := (banks n).surjective i
  · change f (finRotate _ (dual e (out k))) = f (out k)
    rw [dual_out, next_in, outF, outF]
    exact v.1.2 (finRotate n (e k))
  · change f (finRotate _ (dual e (inn k))) = f (inn k)
    rw [dual_in, next_out, inF, inF]
    have h := v.2.2 (upper e ((finRotate n).symm (e k)))
    rw [up_inv e, Equiv.apply_symm_apply] at h
    exact h.symm

private def colorEquiv {n : ℕ} (e : Equiv.Perm (Fin n)) :
    Coloring (dual e) ≃ Coloring (lower e) × Coloring (upper e) where
  toFun := splitColor e
  invFun := joinColor e
  left_inv f := by
    apply Subtype.ext; funext i
    obtain ⟨k | k, rfl⟩ := (banks n).surjective i
    all_goals simp only [splitColor, joinColor, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
    all_goals rfl
  right_inv v := by
    apply Prod.ext <;> apply Subtype.ext <;> funext i
    · change ((banks n).symm ((banks n) (.inl _))).elim _ _ = _
      rw [Equiv.symm_apply_apply]
      simp only [Sum.elim_inl, Equiv.apply_symm_apply]
    · change ((banks n).symm ((banks n) (.inr _))).elim _ _ = _
      rw [Equiv.symm_apply_apply]
      simp only [Sum.elim_inr, Equiv.apply_symm_apply]

private theorem pair_count {A : Type*} [Fintype A] [LinearOrder A]
    (p : A → A) (hp : Function.Involutive p) :
    Fintype.card { i // p i = i } + 2 * Fintype.card { i // i < p i } = Fintype.card A := by
  let close : { i // p i < i } ≃ { i // i < p i } :=
    ⟨fun i ↦ ⟨p i, by simpa only [hp _] using i.2⟩,
      fun i ↦ ⟨p i, by simpa only [hp _] using i.2⟩,
      fun i ↦ Subtype.ext (hp _), fun i ↦ Subtype.ext (hp _)⟩
  let partition : { i // p i = i } ⊕ ({ i // i < p i } ⊕ { i // p i < i }) ≃ A :=
    { toFun := fun z ↦ z.elim Subtype.val (fun w ↦ w.elim Subtype.val Subtype.val)
      invFun := fun i ↦ if h : p i = i then .inl ⟨i, h⟩ else
        if e : i < p i then .inr (.inl ⟨i, e⟩) else .inr (.inr ⟨i, lt_of_le_of_ne (not_lt.mp e) h⟩)
      left_inv := by
        rintro (i | i | i)
        · simp [i.2]
        · simp [i.2, i.2.ne']
        · simp [i.2.ne, i.2.not_gt]
      right_inv := fun i ↦ by dsimp only; split_ifs <;> rfl }
  simpa only [Fintype.card_sum, Fintype.card_congr close, two_mul] using
    Fintype.card_congr partition

private theorem out_ne_in {n : ℕ} (i j : Fin n) : out i ≠ inn j :=
  fun eq ↦ Sum.inl_ne_inr ((banks n).injective (show banks n (.inl i) = banks n (.inr j) from eq))

private theorem dual_free {n : ℕ} (e : Equiv.Perm (Fin n)) (i : Fin (2 * n)) : dual e i ≠ i := by
  obtain ⟨k | k, rfl⟩ := (banks n).surjective i
  · exact (dual_out e k) ▸ (out_ne_in k _).symm
  · exact (dual_in e k) ▸ out_ne_in _ k

private theorem lower_fixed {m : ℕ} (e : Equiv.Perm (Fin (2 * m + 1))) (i : Fin (2 * m + 1)) :
    lower e i = i ↔ i = e 0 := by
  obtain ⟨k, rfl⟩ := e.surjective i
  simp only [lower, Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq]
  constructor
  · intro eq
    have v := congrArg Fin.val eq
    rw [neg_val] at v
    apply Fin.ext
    change k.val = 0
    split_ifs at v <;> omega
  · rintro rfl; exact neg_zero

private theorem upper_fixed {m : ℕ} (e : Equiv.Perm (Fin (2 * m + 1))) (i : Fin (2 * m + 1)) :
    upper e i = i ↔ i = e ⟨m, by omega⟩ := by
  obtain ⟨k, rfl⟩ := e.surjective i
  simp only [upper, Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq, Fin.ext_iff, Fin.val_rev]
  have := k.isLt
  omega

-- The two color bounds multiply to the bound on the slit. Equality therefore holds
-- on the slit exactly when it holds in both original disks.
private theorem slit_planar {m : ℕ} (e : Equiv.Perm (Fin (2 * m + 1))) :
    Noncross (dual e) ↔ Noncross (lower e) ∧ Noncross (upper e) := by
  have D := pair_count _ (dual_inv e)
  have L := pair_count _ (lo_inv e)
  have U := pair_count _ (up_inv e)
  simp only [Fintype.card_subtype, dual_free, Finset.filter_false, Finset.card_empty, zero_add,
    Fintype.card_fin] at D
  simp only [Fintype.card_subtype, lower_fixed, upper_fixed, Finset.filter_eq',
    Finset.mem_univ, ↓reduceIte, Finset.card_singleton, Fintype.card_fin] at L U
  have d : Fintype.card (Arch (dual e)) = 2 * m + 1 := by
    rw [Fintype.card_subtype]; omega
  have l : Fintype.card (Arch (lower e)) = m := by rw [Fintype.card_subtype]; omega
  have u : Fintype.card (Arch (upper e)) = m := by rw [Fintype.card_subtype]; omega
  have cap : Fintype.card (Color × (Arch (dual e) → Color)) =
      Fintype.card (Color × (Arch (lower e) → Color)) *
        Fintype.card (Color × (Arch (upper e) → Color)) := by
    simp only [Fintype.card_prod, Fintype.card_fun, d, l, u, Color, ZMod.card,
      two_mul m, pow_succ, pow_add]
    ring
  have eq := Fintype.card_congr (colorEquiv e)
  rw [Fintype.card_prod] at eq
  have lb := Fintype.card_le_of_injective _ (record_injective (lo_inv e))
  have ub := Fintype.card_le_of_injective _ (record_injective (up_inv e))
  rw [← coloring_max (dual_inv e), ← coloring_max (lo_inv e), ← coloring_max (up_inv e), eq, cap]
  constructor
  · intro same
    have posL : 0 < Fintype.card (Coloring (lower e)) := Fintype.card_pos_iff.mpr
      ⟨⟨fun _ ↦ 0, fun _ ↦ rfl⟩⟩
    have posU : 0 < Fintype.card (Coloring (upper e)) := Fintype.card_pos_iff.mpr
      ⟨⟨fun _ ↦ 0, fun _ ↦ rfl⟩⟩
    exact ⟨le_antisymm lb (by_contra fun no ↦ (ne_of_lt
      (Nat.mul_lt_mul_of_lt_of_le (lt_of_not_ge no) ub (posU.trans_le ub))) same),
      le_antisymm ub (by_contra fun no ↦ (ne_of_lt
        (Nat.mul_lt_mul_of_le_of_lt lb (lt_of_not_ge no) (posL.trans_le lb))) same)⟩
  · rintro ⟨a, b⟩; rw [a, b]

private def painted {n : ℕ} {P : Fin n → Fin n} (hi : Function.Involutive P) (nc : Noncross P)
    (v : Color × (Arch P → Color)) : Coloring P :=
  ⟨paint P v, fun i ↦ by simp only [paint, preserve_under hi nc]⟩

private theorem paint_record {n : ℕ} [NeZero n] {P : Fin n → Fin n} (hi : Function.Involutive P)
    (nc : Noncross P) (f : Coloring P) : painted hi nc (record P f) = f := by
  apply record_injective hi
  apply Prod.ext (paint_zero _ _) (funext fun a ↦ ?_)
  change changeAt (paint P _) a.1 = _
  simp only [paint_change hi, a.2, a.2.not_gt, ↓reduceDIte, sub_zero]

private theorem seam_color {n : ℕ} [NeZero n] {P : Fin n → Fin n} (hi : Function.Involutive P)
    (nc : Noncross P) (j : Fin n) :
    (∀ a : Arch P, ¬ under a.1 (P a.1) j) ↔ ∀ f : Coloring P, f.1 j = f.1 0 := by
  constructor
  · intro empty f
    have eq := congrArg (fun u : Coloring P ↦ u.1 j) (paint_record hi nc f)
    change paint P (record P f) j = f.1 j at eq
    simpa only [paint, empty, ↓reduceIte, Finset.sum_const_zero, add_zero, record] using eq.symm
  · intro same a mem
    let v : Color × (Arch P → Color) := (0, fun b ↦ if b = a then 1 else 0)
    have eq := same (painted hi nc v)
    change paint P v j = paint P v 0 at eq
    rw [paint_zero] at eq
    have one : paint P v j = 1 := by
      simp only [paint, v, zero_add]
      rw [Finset.sum_eq_single a]
      · simp [mem]
      · intro b _ ne; simp [ne]
      · simp
    exact one_ne_zero (one.symm.trans eq)

-- The seam and the lower tip are on the same face exactly when every face coloring
-- gives them the same value. After slitting this tests the face at gap zero.
private theorem tip_exposed {m : ℕ} (e : Equiv.Perm (Fin (2 * m + 1))) (nc : Noncross (dual e)) :
    (∀ a, ¬ (a < e 0 ∧ e 0 < lower e a)) ↔
      ∀ a : Arch (dual e), ¬ under a.1 (dual e a.1) (out (e.symm (Fin.last (2 * m)))) := by
  let Q := lower e
  let tip := e 0
  have fix : Q tip = tip := (lower_fixed e _).mpr rfl
  have lo := ((slit_planar e).mp nc).1
  have vis : (∀ a, ¬ (a < tip ∧ tip < Q a)) ↔ ∀ a : Arch Q, ¬ under a.1 (Q a.1) tip := by
    constructor
    · intro no a h
      have ne : tip ≠ Q a.1 := fun eq ↦ h.1.ne ((lo_inv e).injective (eq.symm.trans fix.symm))
      exact no _ ⟨h.1, lt_of_le_of_ne h.2 ne⟩
    · intro no a h; exact no ⟨a, h.1.trans h.2⟩ ⟨h.1, h.2.le⟩
  rw [vis, seam_color (dual_inv e) nc, seam_color (lo_inv e) lo]
  let k := e.symm (Fin.last (2 * m))
  have zero : out (0 : Fin (2 * m + 1)) = 0 := rfl
  have sides (f : Coloring (dual e)) :
      f.1 (out k) = (splitColor e f).1.1 0 ∧ f.1 0 = (splitColor e f).1.1 tip := by
    have a : (finRotate (2 * m + 1)).symm 0 = Fin.last (2 * m) :=
      (finRotate _).symm_apply_eq.mpr (finRotate_last.symm)
    have b := (splitColor e f).1.2 tip
    rw [show lower e tip = tip from fix] at b
    change f.1 (out k) = f.1 (out (e.symm ((finRotate _).symm 0))) ∧ _
    rw [a]
    refine ⟨rfl, ?_⟩
    rw [← b]
    change f.1 0 = f.1 (out (e.symm ((finRotate _).symm (finRotate _ (e 0)))))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, zero]
  constructor
  · intro h f
    exact (sides f).1.trans ((h _).symm.trans (sides f).2.symm)
  · intro h g
    obtain ⟨f, eq⟩ := (colorEquiv e).surjective (g, ⟨fun _ ↦ 0, fun _ ↦ rfl⟩)
    have loEq : (splitColor e f).1 = g := congrArg Prod.fst eq
    rw [← loEq]
    exact (sides f).2.symm.trans ((h f).symm.trans (sides f).1)

private theorem empty_arch {n : ℕ} (P : NCMatching n) (i : Fin (2 * n)) :
    (∀ a : Arch P.toFun, ¬ under a.1 (P a.1) i) ↔ P.isExteriorArch i (P i) := by
  rw [ReturnFold.mark_iff, return_empty]
  simp only [crossing, Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies]
  exact ⟨fun f a ha ↦ f ⟨a, ha.1.trans_le ha.2⟩ ha, fun f a ↦ @f a.1⟩

private theorem bank_connected {n : ℕ} (e : Equiv.Perm (Fin n)) :
    IsOverlayConnected (dual e) (rainbow n) := by
  let r := river e
  have between (k : Fin n) : OverlayPath (dual e) (rainbow n).toFun (out k) (out (r k)) :=
    Relation.ReflTransGen.tail (Relation.ReflTransGen.single (Or.inl (dual_out e k).symm))
      (Or.inr (Fin.rev_rev _).symm)
  have all (a b : Fin n) : OverlayPath (dual e) (rainbow n).toFun (out a) (out b) := by
    have := a.neZero
    let t := e b - e a
    have reach (i : Fin n) : OverlayPath (dual e) (rainbow n).toFun (out a)
        (out (e.symm (e a + i))) := by
      have zero : OverlayPath (dual e) (rainbow n).toFun (out a) (out (e.symm (e a + 0))) := by
        simp only [add_zero, Equiv.symm_apply_apply]; exact .refl
      cases n with
      | zero => exact a.elim0
      | succ n =>
        induction i using Fin.induction with
        | zero => exact zero
        | succ i ih =>
          apply ih.trans
          have eq : r (e.symm (e a + i.castSucc)) = e.symm (e a + i.succ) := by
            simp only [r, river, Equiv.trans_apply, Equiv.apply_symm_apply, finRotate_apply,
              Fin.coeSucc_eq_succ, add_assoc]
          rw [← eq]; exact between _
    simpa [t] using reach t
  have cross (a : Fin n) : OverlayPath (dual e) (rainbow n).toFun (inn a) (out a) :=
    .single (.inr (Fin.rev_rev _).symm)
  intro x y
  obtain ⟨a | a, rfl⟩ := (banks n).surjective x <;>
    obtain ⟨b | b, rfl⟩ := (banks n).surjective y
  · exact all a b
  · exact (all a b).tail (.inr rfl)
  · exact (cross a).trans (all a b)
  · exact ((cross a).trans (all a b)).tail (.inr rfl)

private theorem pair_connected {n : ℕ} (e : Equiv.Perm (Fin n)) :
    IsOverlayConnected (upper e) (lower e) := by
  intro a b
  have := a.neZero
  let t := e.symm b - e.symm a
  have walk (i : Fin n) : OverlayPath (upper e) (lower e) a (e (e.symm a + i)) := by
    cases n with
    | zero => exact a.elim0
    | succ n =>
      induction i using Fin.induction with
      | zero => simp only [add_zero, Equiv.apply_symm_apply]; exact .refl
      | succ i ih =>
        apply (ih.tail (Or.inl rfl)).tail
        right
        simp only [upper, lower, Equiv.symm_apply_apply, ← next_rev, Fin.rev_rev, finRotate_apply,
          ← Fin.coeSucc_eq_succ, add_assoc]
  simpa [t] using walk t

private abbrev Chart (m : ℕ) :=
  { e : Equiv.Perm (Fin (2 * m + 1)) // Noncross (dual e) ∧
    ∀ a : Arch (dual e), ¬ under a.1 (dual e a.1) (out (e.symm (Fin.last (2 * m)))) }

private def quotientOfChart {m : ℕ} (c : Chart m) : OpenSlitDiagram m := by
  let e := c.1
  have nc := (slit_planar e).mp c.2.1
  let P : NCDefectMatching m :=
    ⟨upper e, e ⟨m, by omega⟩, up_inv e, upper_fixed e, nc.2⟩
  let Q : NCDefectMatching m := ⟨lower e, e 0, lo_inv e, lower_fixed e, nc.1⟩
  exact ⟨(P, Q), pair_connected e, (tip_exposed e c.2.1).mpr c.2.2⟩

private theorem chart_road {m : ℕ} (c : Chart m) : roadOrder (quotientOfChart c) = c.1 := by
  let x := quotientOfChart c
  apply Equiv.ext
  apply congrFun
  apply eq_by_rotation
  · exact number_zero _ _ _
  · intro i ih
    change roadOrder x (finRotate _ i) = _
    have step : roadOrder x (finRotate _ i) = road x (roadOrder x i) := number_next _ _ _ _
    rw [step, ih]
    change lower c.1 (upper c.1 (c.1 i)) = c.1 (finRotate _ i)
    simp only [lower, upper, Equiv.symm_apply_apply, ← next_rev, Fin.rev_rev]

private noncomputable def chartEquivQuotient (m : ℕ) : Chart m ≃ OpenSlitDiagram m := by
  apply Equiv.ofBijective quotientOfChart
  constructor
  · intro a b eq
    exact Subtype.ext ((chart_road a).symm.trans ((congrArg roadOrder eq).trans (chart_road b)))
  · intro x
    let e := roadOrder x
    have upperEq : upper e = x.1.1.toFun := funext fun i ↦ by
      obtain ⟨k, rfl⟩ := e.surjective i
      simpa only [upper, Equiv.symm_apply_apply] using (road_upper x k).symm
    have lowerEq : lower e = x.1.2.toFun := funext fun i ↦ by
      obtain ⟨k, rfl⟩ := e.surjective i
      simpa only [lower, Equiv.symm_apply_apply] using (road_lower x k).symm
    have u : Noncross (upper e) := upperEq ▸ x.1.1.noncrossing
    have l : Noncross (lower e) := lowerEq ▸ x.1.2.noncrossing
    have nc := (slit_planar e).mpr ⟨l, u⟩
    have z : e 0 = x.1.2.defect := number_zero _ _ _
    have t : e ⟨m, by omega⟩ = x.1.1.defect :=
      (x.1.1.fixed_iff _).mp (upperEq ▸ (upper_fixed e _).mpr rfl)
    let c : Chart m := ⟨e, nc, (tip_exposed e nc).mp (by rw [lowerEq, z]; exact x.2.2)⟩
    exact ⟨c, Subtype.ext (Prod.ext (NCDefectMatching.ext upperEq t)
      (NCDefectMatching.ext lowerEq z))⟩

private def matchingOfChart {m : ℕ} (c : Chart m) : NCMatching (2 * m + 1) :=
  ⟨dual c.1, dual_inv c.1, dual_free c.1, c.2.1⟩

private def markOfChart {m : ℕ} (c : Chart m) : SemiMarked (2 * m + 1) :=
  ⟨(⟨matchingOfChart c, bank_connected c.1⟩, _), (empty_arch (matchingOfChart c) _).mp c.2.2⟩

private theorem out_inj {n : ℕ} : Function.Injective (@out n) := by
  intro i j eq
  exact Sum.inl.inj ((banks n).injective (show banks n (.inl i) = banks n (.inl j) from eq))

private theorem in_inj {n : ℕ} : Function.Injective (@inn n) :=
  fun _ _ eq ↦ out_inj (Fin.rev_injective eq)

private theorem mark_chart_injective {m : ℕ} : Function.Injective (@markOfChart m) := by
  intro c d eq
  let n := 2 * m + 1
  let e := c.1
  let f := d.1
  have same : (dual e : Fin (2 * n) → _) = (dual f : Fin (2 * n) → _) :=
    congrArg (fun x : SemiMarked n ↦ x.1.1.1.toFun) eq
  have r : river e = river f := by
    apply Equiv.ext
    intro i
    apply in_inj
    exact (dual_out e i).symm.trans ((congrFun same _).trans (dual_out f i))
  have seam : e.symm (Fin.last (2 * m)) = f.symm (Fin.last (2 * m)) :=
    out_inj (congrArg (fun x : SemiMarked n ↦ x.1.2) eq)
  have step (i : Fin n) (ih : e.symm i = f.symm i) :
      e.symm (finRotate n i) = f.symm (finRotate n i) := by
    calc
      _ = river e (e.symm i) := by simp [river]
      _ = river f (f.symm i) := by rw [r, ih]
      _ = _ := by simp [river]
  have zero := step _ seam
  rw [finRotate_last] at zero
  have rev : e.symm = f.symm := Equiv.ext (congrFun (eq_by_rotation zero step))
  exact Subtype.ext (congrArg Equiv.symm rev)

private def bankIndex {n : ℕ} (i : Fin (2 * n)) : Fin n := ((banks n).symm i).elim id id

private theorem index_out {n : ℕ} (i : Fin n) : bankIndex (out i) = i := by
  change ((banks n).symm (banks n (.inl i))).elim id id = _
  rw [Equiv.symm_apply_apply]; rfl

private theorem index_in {n : ℕ} (i : Fin n) : bankIndex (inn i) = i := by
  change ((banks n).symm (banks n (.inr i))).elim id id = _
  rw [Equiv.symm_apply_apply]; rfl

private theorem rejoin {n : ℕ} (P : NCMatching n) (i : Fin n) :
    P (out i) = inn (bankIndex (P (out i))) := by
  obtain ⟨k | k, eq⟩ := (banks n).surjective (P (out i))
  · change out k = P (out i) at eq
    have parity := P.parity_ne (out i)
    rw [← eq] at parity
    simp [out] at parity
  · change inn k = P (out i) at eq
    rw [← eq, index_in]

private noncomputable def riverOf {n : ℕ} (P : NCMatching n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun i ↦ bankIndex (P (out i)))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j eq ↦ out_inj
      (P.involutive.injective ((rejoin P i).trans ((congrArg inn eq).trans (rejoin P j).symm))),
      rfl⟩)

private theorem rejoin_in {n : ℕ} (P : NCMatching n) (i : Fin n) :
    P (inn i) = out ((riverOf P).symm i) := by
  obtain ⟨k, rfl⟩ := (riverOf P).surjective i
  rw [Equiv.symm_apply_apply, ← show P (out k) = inn (riverOf P k) from rejoin P k, P.involutive]

private theorem river_cycle {n : ℕ} (P : SemiMeander n) : Cycle (riverOf P.1) := by
  let r := riverOf P.1
  refine ⟨r.bijOn (fun _ ↦ by simp), fun a _ b _ ↦ ?_⟩
  have reach (i : Fin (2 * n)) : r.SameCycle a (bankIndex i) := by
    induction P.2 (out a) i with
    | refl => rw [index_out]
    | @tail i j _ hit ih =>
      obtain ⟨k | k, rfl⟩ := (banks n).surjective i <;> rcases hit with rfl | rfl
      · change r.SameCycle a (bankIndex (P.1 (out k)))
        rw [rejoin, index_in]
        exact (index_out k ▸ ih).apply_right
      · change r.SameCycle a (bankIndex (inn k))
        rw [index_in]
        exact index_out k ▸ ih
      · change r.SameCycle a (bankIndex (P.1 (inn k)))
        rw [rejoin_in, index_out]
        exact (index_in k ▸ ih).symm_apply_right
      · change r.SameCycle a (bankIndex (out k).rev.rev)
        rw [Fin.rev_rev, index_out]
        exact index_in k ▸ ih
  simpa only [index_out] using reach (out b)

private noncomputable def chartEquivMarked (m : ℕ) : Chart m ≃ SemiMarked (2 * m + 1) := by
  apply Equiv.ofBijective markOfChart
  refine ⟨mark_chart_injective, fun x ↦ ?_⟩
  let n := 2 * m + 1
  let P := x.1.1.1
  let p := x.1.2
  have emp := (return_empty P p).mp ((ReturnFold.mark_iff _ _).mp x.2)
  have even := crossing_parity P p
  rw [emp, Finset.card_empty] at even
  let k : Fin n := ⟨p.val / 2, by have := p.isLt; omega⟩
  have pk : out k = p := Fin.ext (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero even))
  let r := riverOf P
  let u := numberCycle r (river_cycle x.1.1) (r k)
  let e := u.symm
  have zero : u 0 = r k := number_zero _ _ _
  have step (a : Fin n) : u (finRotate n a) = r (u a) := number_next _ _ _ _
  have seam : u (Fin.last (2 * m)) = k := by
    apply r.injective
    rw [← step, finRotate_last, zero]
  have riverEq : river e = r := by
    apply Equiv.ext
    intro i
    obtain ⟨i, rfl⟩ := u.surjective i
    simpa only [river, e, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.symm_symm] using step i
  have dualEq : (dual e : Fin (2 * n) → _) = P.toFun := by
    funext i
    obtain ⟨a | a, rfl⟩ := (banks n).surjective i
    · change dual e (out a) = _
      rw [dual_out, riverEq]
      exact (rejoin _ _).symm
    · change dual e (inn a) = _
      rw [dual_in, riverEq]
      exact (rejoin_in _ _).symm
  have markEq : out (e.symm (Fin.last (2 * m))) = p := (congrArg out seam).trans pk
  have nc : Noncross (dual e) := dualEq ▸ P.noncrossing
  have valid : ∀ a : Arch (dual e), ¬ under a.1 (dual e a.1) (out (e.symm (Fin.last (2 * m)))) := by
    rw [markEq]
    rw [dualEq]
    exact (empty_arch _ _).mpr x.2
  exact ⟨⟨e, nc, valid⟩, Subtype.ext (Prod.ext (Subtype.ext (NCMatching.ext dualEq)) markEq)⟩

end Slit


private def semiMarkedSigma (h : ℕ) : SemiMarked h ≃ (P : SemiMeander h) × Mark P.1 :=
  ⟨fun x ↦ ⟨x.1.1, x.1.2, x.2⟩, fun x ↦ ⟨(x.1, x.2.1), x.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private theorem semiMarked_card (h : ℕ) (hh : 1 ≤ h) :
    Fintype.card (SemiMarked h) = markedSemiMeanderCount h := by
  rw [Fintype.card_congr (semiMarkedSigma h), Fintype.card_sigma]
  simp only [markedSemiMeanderCount, show h ≠ 0 by omega, ↓reduceIte, mark_card]

private theorem half_turn_marked (m : ℕ) :
    openHalfTurnHeightOneCount (2 * m + 1) = markedSemiMeanderCount (2 * m + 1) := by
  let slit := (Slit.chartEquivQuotient m).symm.trans (Slit.chartEquivMarked m)
  rw [openHalfTurnHeightOneCount_eq_slit, Fintype.card_congr slit, semiMarked_card _ (by omega)]

/-- A height-one gap at odd order contributes the marked rainbow and reflected open counts. -/
theorem openHeightOneGapCount_odd_mod_four (h : ℕ) (hh : 3 ≤ h) (hodd : h % 2 = 1) :
    openHeightOneGapCount h ≡ markedSemiMeanderCount h + openMeanderCount h [MOD 4] := by
  have slit := half_turn_marked (h / 2)
  rw [show 2 * (h / 2) + 1 = h by omega] at slit
  simpa only [slit] using openHeightOneGapCount_odd_mod_four_reduction h hh hodd

/-- The excess exterior weight detects precisely the Mersenne odd parts greater than one. -/
theorem openExteriorWeight_mod_four (h : ℕ) (hh : 1 ≤ h) :
    openExteriorWeight h ≡ openMeanderCount (2 * h) +
      2 * (decide (3 ≤ oddPart h) && isPowTwo (oddPart h + 1)).toNat [MOD 4] := by
  by_cases one : h = 1
  · subst h; decide +kernel
  by_cases even : h % 2 = 0
  · exact openExteriorWeight_even_mod_four h (by omega) even
  · exact (openExteriorWeight_odd_mod_four_iff_height h (by omega) (by omega)).mpr
      (openHeightOneGapCount_odd_mod_four h (by omega) (by omega))

/-! ## Marking and extending the outer rainbow rung -/

namespace MarkedRung

open ReflectionFold

private abbrev FixedRainbow (h : ℕ) :=
  { x : OpenMeander (2 * h) // x.1.1 = full (rainbow h) }

private noncomputable def cutEquiv (h : ℕ) (hh : 1 ≤ h) : SemiMarked h ≃ FixedRainbow h := by
  let narrow := { x : MarkedClosedMeander h // x.1.1.1.1 = rainbow h }
  let e : SemiMarked h ≃ narrow :=
    { toFun := fun x ↦ ⟨⟨(⟨(rainbow h, x.1.1.1), x.1.1.2.symm⟩, x.1.2), x.2⟩, rfl⟩
      invFun := fun x ↦ ⟨(⟨x.1.1.1.1.2, by
        exact (congrArg (fun M : NCMatching h ↦ IsOverlayConnected x.1.1.1.1.2.toFun M.toFun)
          x.2).mp x.1.1.1.2.symm⟩, x.1.1.2), x.1.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ Subtype.ext (Subtype.ext (Prod.ext
        (Subtype.ext (Prod.ext x.2.symm rfl)) rfl)) }
  apply e.trans
  apply (openMeanderEvenEquivMarkedClosed h hh).symm.subtypeEquiv
  intro x
  have up : ((openMeanderEvenEquivMarkedClosed h hh).symm x).1.1 = full x.1.1.1.1 := by
    cases h with
    | zero => omega
    | succ _ => rfl
  rw [up]
  exact ⟨congrArg full, fun he ↦ NCMatching.ext (congrArg NCPartialMatching.toFun he)⟩

private def diagramEquiv (h : ℕ) (hh : 1 ≤ h) : FixedRainbow h ≃ Diagram (2 * h) where
  toFun x := ⟨ReturnFold.pageOf x.1.1.2, by
    have hc := x.1.2.2.2.symm
    rw [x.2] at hc
    exact hc, ReturnFold.lower_exists x.1⟩
  invFun d := by
    let P := full (rainbow h)
    have count := ReturnFold.fold_counts (by omega : 0 < 2 * h) (ReturnFold.pageOf P) d.1
      d.2.2 d.2.1.symm
    exact ⟨⟨(P, ReturnFold.partialOf d.1), count.1, count.2, d.2.1.symm⟩, rfl⟩
  left_inv x := Subtype.ext (Subtype.ext (Prod.ext x.2.symm rfl))
  right_inv _ := rfl

private theorem quarter_axis (m : ℕ) (i : Fin (2 * (2 * m))) :
    halfReflect (2 * m) (rotPerm (2 * m) m i) = rotPerm (2 * m) m i.rev := by
  apply Fin.ext
  change (halfTurnPerm _ (rotPerm _ _ i).rev).val = _
  simp only [halfTurnPerm_val, Fin.val_rev, rotPerm_val]
  have := i.isLt
  have red (u : ℕ) (hu : u < 2 * (2 * (2 * m))) :
      u % (2 * (2 * m)) = if u < 2 * (2 * m) then u else u - 2 * (2 * m) := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  simp only [red _ (show i.val + m < _ by omega), red _ (show 2 * (2 * m) - (i.val + 1) + m < _
    by omega)]
  split_ifs <;> first | contradiction | omega

private noncomputable def symmetricDiagramEquiv (m : ℕ) (hm : 1 ≤ m) :
    { P : SemiMeander (2 * m) // actReflEdge _ (actHalfTurn _ P.1) = P.1 } ≃ Diagram (2 * m) := by
  let n := 2 * m
  let s := halfReflect n
  have inv : Function.Involutive s := fun i ↦ by
    change halfTurnPerm n (halfTurnPerm n i.rev).rev = i
    rw [← halfTurn_rev, Fin.rev_rev, halfTurnPerm_involutive]
  have conj (P : NCMatching n) (i) : actReflEdge n (actHalfTurn n P) i = s (P (s i)) := by
    change (actHalfTurn n P i.rev).rev = _
    rw [actHalfTurn_apply, ← halfTurn_rev]
    rfl
  have symm (P : NCMatching n) :
      actReflEdge n (actHalfTurn n P) = P ↔ Function.Commute s P.toFun := by
    constructor
    · intro he i
      have h := congrArg (fun A : NCMatching n ↦ A (s i)) he
      simpa only [conj, inv i] using h
    · intro h
      exact NCMatching.ext (funext fun i ↦
        (conj P i).trans ((h _).trans (congrArg P.toFun (inv i))))
  let flip : { P : SemiMeander n // actReflEdge n (actHalfTurn n P.1) = P.1 } ≃
      { P : NCMatching n // Function.Commute s P.toFun ∧ IsOverlayConnected P Fin.rev } :=
    ⟨fun P ↦ ⟨P.1.1, (symm _).mp P.2, P.1.2⟩, fun P ↦ ⟨⟨P.1, P.2.2⟩, (symm _).mpr P.2.1⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  have ht (i) : (rotPerm n m i).rev = rotPerm n m (halfReflect n i) := by
    change _ = rotPerm n m (halfTurnPerm n i.rev)
    rw [rotate_halfTurn, ← quarter_axis m i]
    exact (halfTurnPerm_involutive n _).symm
  let e := rotatedEquiv n m (by dsimp [n]; omega) s Fin.rev (quarter_axis m) ht
  exact flip.trans e

end MarkedRung

/-- Extending the marked exterior arch through two new sites gives the next semi-meander count. -/
theorem markedSemiMeanderCount_eq_succ (h : ℕ) (hh : 1 ≤ h) :
    markedSemiMeanderCount h = semiMeanderCount (h + 1) := by
  by_cases one : h = 1
  · subst h; rw [semiMeanderCount_two]; decide +kernel
  let e := ((MarkedRung.cutEquiv h hh).trans (MarkedRung.diagramEquiv h hh)).trans
    (MarkedRung.symmetricDiagramEquiv h hh).symm
  rw [← semiMarked_card h hh, Fintype.card_congr e, semiMeander_s_fixed_card h (by omega)]

end ModuloFourMeanders
