import ModuloFourMeanders.Mod4.TutteSurgery

/-! # The exterior-arch rainbow fold -/

namespace ModuloFourMeanders

/-- Signed disk with an exterior arch to the left of its defect. -/
def RightMarkedDiagram (m : ℕ) := { dp : DiskDiagram m × Fin (2 * m + 1) //
  dp.1.1.isExteriorArch dp.2 (dp.1.1 dp.2) ∧ dp.1.1 dp.2 < dp.1.1.defect }
  deriving Fintype, DecidableEq

variable {m : ℕ}

private abbrev SignedMark (m : ℕ) := { dp : DiskDiagram m × Fin (2 * m + 1) //
  dp.1.1.isExteriorArch dp.2 (dp.1.1 dp.2) ∧
    (dp.1.1 dp.2 < dp.1.1.defect ∨ dp.1.1.defect < dp.2) }

private def flip (u : SignedMark m) : SignedMark m := by
  let d := u.1.1
  let p := u.1.2
  refine ⟨(d.reverse, (d.1 p).rev), ?_⟩
  have e : d.reverse.1 (d.1 p).rev = p.rev := by
    change (d.1 (d.1 p).rev.rev).rev = _
    simp
  refine ⟨e.symm ▸ d.1.reverse_exterior u.2.1, ?_⟩
  change d.reverse.1 (d.1 p).rev < d.1.defect.rev ∨ d.1.defect.rev < (d.1 p).rev
  rw [e, Fin.rev_lt_rev, Fin.rev_lt_rev]
  exact u.2.2.symm

private theorem flip_twice (u : SignedMark m) : flip (flip u) = u := by
  apply Subtype.ext
  apply Prod.ext u.1.1.reverse_reverse
  change ((u.1.1.1 (u.1.1.1 u.1.2).rev.rev).rev).rev = _
  simp

private def repEquiv {α : Type*} (f : α → α) (hf : Function.Involutive f)
    (P Q : α → Prop) [DecidablePred P] [DecidablePred Q]
    (hp : ∀ a, P (f a) ↔ ¬ P a) (hq : ∀ a, Q (f a) ↔ ¬ Q a) :
    {a // P a} ≃ {a // Q a} where
  toFun a := if h : Q a.1 then ⟨a, h⟩ else ⟨f a, (hq _).2 h⟩
  invFun a := if h : P a.1 then ⟨a, h⟩ else ⟨f a, (hp _).2 h⟩
  left_inv := by
    rintro ⟨a, ha⟩
    by_cases h : Q a <;> simp [h, ha, hp, hf a]
  right_inv := by
    rintro ⟨a, ha⟩
    by_cases h : P a <;> simp [h, ha, hq, hf a]

private def right (u : SignedMark m) := u.1.1.1 u.1.2 < u.1.1.1.defect

private instance : DecidablePred (@right m) := fun _ ↦ inferInstanceAs (Decidable (_ < _))

private def normMarkEquiv (m : ℕ) :
    MarkedDiagram m ≃ {u : SignedMark m // u.1.1.isNormalized} where
  toFun := fun ⟨⟨⟨d, hn⟩, p⟩, he, ha⟩ ↦ by
    refine ⟨⟨(d, p), he, ?_⟩, hn⟩
    have hp : p ≠ d.1.defect := by
      intro hh
      exact he.1.ne (((d.1.fixed_iff p).2 hh).symm)
    have hq : d.1 p ≠ d.1.defect := by
      intro hh
      apply hp
      rw [← d.1.apply_apply p, hh, (d.1.fixed_iff _).2 rfl]
    exact Or.imp (fun h ↦ lt_of_le_of_ne h hq) (fun h ↦ lt_of_le_of_ne h hp.symm)
      (by change ¬ (p < d.1.defect ∧ d.1.defect < d.1 p) at ha; grind)
  invFun := fun ⟨⟨⟨d, p⟩, he, ha⟩, hn⟩ ↦
    ⟨(⟨d, hn⟩, p), he, fun ⟨hl, hr⟩ ↦ ha.elim (not_lt_of_gt hr) (not_lt_of_gt hl)⟩
  left_inv := by rintro ⟨⟨⟨d, hn⟩, p⟩, he, ha⟩; rfl
  right_inv := by rintro ⟨⟨⟨d, p⟩, h⟩, hn⟩; rcases h with ⟨_, h | h⟩ <;> rfl

private def rightMarkEquiv (m : ℕ) : RightMarkedDiagram m ≃ {u : SignedMark m // right u} where
  toFun := fun ⟨dp, he, hr⟩ ↦ ⟨⟨dp, he, .inl hr⟩, hr⟩
  invFun := fun ⟨⟨dp, he, _⟩, hr⟩ ↦ ⟨dp, he, hr⟩
  left_inv := by rintro ⟨dp, he, hr⟩; rfl
  right_inv := by rintro ⟨⟨⟨d, p⟩, h⟩, hn⟩; rcases h with ⟨_, h | h⟩ <;> rfl

/-- Choose the sign of the disk by the side of its marked arch containing the singleton. -/
def markedDiagramEquivRight (m : ℕ) (hm : 1 ≤ m) : MarkedDiagram m ≃ RightMarkedDiagram m := by
  refine (normMarkEquiv m).trans ((repEquiv flip flip_twice _ right
    (fun u ↦ u.1.1.reverse_normalized hm) ?_).trans (rightMarkEquiv m).symm)
  intro u
  change (u.1.1.1 (u.1.1.1 u.1.2).rev.rev).rev < u.1.1.1.defect.rev ↔ ¬ right u
  simp only [Fin.rev_rev, NCDefectMatching.apply_apply, Fin.rev_lt_rev, right]
  have := u.2.2
  have := u.2.1.1
  grind

/-! ## Reflection on the unfolded sites

Across each outer rung the shorter block and its image are reversed together. On the
longer interval, the two consecutive blocks are reversed separately. This is the cyclic
reflection in the folded picture, written in the original site coordinates.
-/

private abbrev Site (m : ℕ) := Fin (2 * m + 1)

private def cut (u : RightMarkedDiagram m) : ℕ := (u.1.1.1 u.1.2).val + 1

private theorem cut_bounds (u : RightMarkedDiagram m) : 2 ≤ cut u ∧ cut u ≤ 2 * m := by
  have h := u.2.1.1
  have g := u.2.2
  simp only [Fin.lt_def] at h g
  have := u.1.1.1.defect.isLt
  unfold cut
  omega

private theorem prefix_closed (u : RightMarkedDiagram m) (i : Site m) (hi : i.val < cut u) :
    (u.1.1.1 i).val < cut u := by
  let Q := u.1.1.1
  let p := u.1.2
  let q := Q p
  change i.val < q.val + 1 at hi
  change (Q i).val < q.val + 1
  have he : Q.isExteriorArch p q := u.2.1
  by_contra! hc
  have hqi : q < Q i := by change q.val < (Q i).val; omega
  rcases lt_trichotomy i p with h | rfl | h
  · exact he.2.2 _ h hqi
  · exact (lt_irrefl _ hqi)
  rcases lt_or_eq_of_le (show i ≤ q by change i.val ≤ q.val; omega) with hiq | rfl
  · exact Q.noncrossing p i q (Q i) h hiq hqi rfl rfl
  · change Q p < Q (Q p) at hqi
    exact he.1.asymm (by simpa using hqi)

private theorem cut_side (u : RightMarkedDiagram m) (i : Site m) :
    (u.1.1.1 i).val < cut u ↔ i.val < cut u :=
  ⟨fun h ↦ by simpa using prefix_closed u (u.1.1.1 i) h, prefix_closed u i⟩

/-- The prefix ending at the right endpoint has a fixed-point-free partner map. -/
theorem rightMarked_cut_even (u : RightMarkedDiagram m) : (u.1.1.1 u.1.2).val.succ % 2 = 0 := by
  let f (i : Fin (cut u)) : Fin (cut u) :=
    ⟨(u.1.1.1 ⟨i.val, by have := (cut_bounds u).2; omega⟩).val, prefix_closed u _ i.isLt⟩
  have hinv : Function.Involutive f := fun i ↦ Fin.ext (congrArg (Fin.val (n := 2 * m + 1))
    (u.1.1.1.apply_apply ⟨i.val, by have := (cut_bounds u).2; omega⟩))
  have hfree (i : Fin (cut u)) : f i ≠ i := by
    intro he
    let j : Site m := ⟨i.val, by have := (cut_bounds u).2; omega⟩
    have hj : u.1.1.1 j = j := Fin.ext (congrArg (Fin.val (n := cut u)) he)
    have hd := congrArg Fin.val ((u.1.1.1.fixed_iff _).1 hj)
    have hg := u.2.2
    change _ < _ at hg
    have hi := i.isLt
    unfold cut at hi
    change i.val = _ at hd
    simp only [Fin.lt_def] at hg
    omega
  have h := card_mod_two_of_free_involution f hinv hfree
  convert h using 2
  exact (Fintype.card_fin _).symm

/-- In unfolded coordinates the reflection reverses both outer blocks and the middle block. -/
private def foldSite (m k : ℕ) (i : Site m) : Site m :=
  let t := min k (2 * m + 1 - k)
  ⟨if i.val < t then t - 1 - i.val
   else if i.val < 2 * m + 1 - t then 2 * m - i.val
   else 2 * m + (2 * m + 1 - t) - i.val, by
    dsimp [t]
    split_ifs <;> omega⟩

private theorem fold_site_inv (k : ℕ) (i : Site m) : foldSite m k (foldSite m k i) = i := by
  apply Fin.ext
  simp only [foldSite]
  split_ifs <;> omega

private theorem fold_rainbow (k : ℕ) (i : Site m) :
    foldSite m k (oddRainbow m i) = oddRainbow m (foldSite m k i) := by
  apply Fin.ext
  dsimp only [foldSite, oddRainbow]
  generalize ht : min k (2 * m + 1 - k) = t
  have h := i.isLt
  by_cases h₁ : i.val < t <;> by_cases h₂ : i.val < 2 * m + 1 - t <;>
    by_cases h₃ : 2 * m - i.val < t <;> by_cases h₄ : 2 * m - i.val < 2 * m + 1 - t <;>
    simp only [ite_true, ite_false, *] <;> omega

private theorem fold_side (k : ℕ) (hk : k ≤ 2 * m) (i : Site m) :
    (foldSite m k i).val < k ↔ i.val < k := by
  simp only [foldSite]
  split_ifs <;> omega

private def foldPerm (m k : ℕ) : Equiv.Perm (Site m) :=
  ⟨foldSite m k, foldSite m k, fold_site_inv k, fold_site_inv k⟩

private theorem fold_order (k : ℕ) (hk : k ≤ 2 * m) {a b c d : Site m}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hs : d.val < k ∨ k ≤ a.val) :
    let f := foldSite m k
    (f d < f c ∧ f c < f b ∧ f b < f a) ∨
    (f a < f d ∧ f d < f c ∧ f c < f b) ∨
    (f b < f a ∧ f a < f d ∧ f d < f c) ∨
    (f c < f b ∧ f b < f a ∧ f a < f d) := by
  simp only [foldSite, Fin.lt_def] at *
  split_ifs <;> omega

private def foldedPage (u : RightMarkedDiagram m) : NCDefectMatching m where
  toFun i := foldSite m (cut u) (u.1.1.1 (foldSite m (cut u) i))
  defect := foldSite m (cut u) u.1.1.1.defect
  involutive i := by simp [fold_site_inv]
  fixed_iff i := by
    let f := foldSite m (cut u)
    have h (x y : Site m) : f x = y ↔ x = f y :=
      ⟨fun he ↦ he ▸ (fold_site_inv _ x).symm, fun he ↦ he ▸ fold_site_inv _ y⟩
    rw [h, u.1.1.1.fixed_iff]
    exact h _ _
  noncrossing a b c d hab hbc hcd hac hbd := by
    let f := foldSite m (cut u)
    let Q := u.1.1.1
    have ac : Q (f a) = f c := hac ▸ (fold_site_inv _ _).symm
    have bd : Q (f b) = f d := hbd ▸ (fold_site_inv _ _).symm
    have ca : Q (f c) = f a := ac ▸ Q.involutive _
    have db : Q (f d) = f b := bd ▸ Q.involutive _
    have side (i j : Site m) (he : Q (f i) = f j) : i.val < cut u ↔ j.val < cut u := by
      rw [← fold_side _ (cut_bounds u).2 i, ← fold_side _ (cut_bounds u).2 j]
      change (f i).val < _ ↔ (f j).val < _
      rw [← he]
      exact (cut_side u _).symm
    have h₁ := side _ _ ac
    have h₂ := side _ _ bd
    have hs : d.val < cut u ∨ cut u ≤ a.val := by
      simp only [Fin.lt_def] at hab hbc hcd
      omega
    rcases fold_order _ (cut_bounds u).2 hab hbc hcd hs with h | h | h | h
    · exact Q.noncrossing _ _ _ _ h.1 h.2.1 h.2.2 db ca
    · exact Q.noncrossing _ _ _ _ h.1 h.2.1 h.2.2 ac db
    · exact Q.noncrossing _ _ _ _ h.1 h.2.1 h.2.2 bd ac
    · exact Q.noncrossing _ _ _ _ h.1 h.2.1 h.2.2 ca bd

private def foldedDisk (u : RightMarkedDiagram m) : DiskDiagram m := by
  let e := foldPerm m (cut u)
  have h := (isOverlayConnected_conj e u.1.1.1 (oddRainbow m)).2 u.1.1.2
  have he : e ∘ oddRainbow m ∘ e.symm = oddRainbow m := by
    funext i
    change foldSite m (cut u) (oddRainbow m (foldSite m (cut u) i)) = _
    rw [fold_rainbow, fold_site_inv]
  exact ⟨foldedPage u, he ▸ h⟩

private def lastPrefix (u : RightMarkedDiagram m) := u.1.1.1 u.1.2

private theorem fold_cut_side (u : RightMarkedDiagram m) (i : Site m) :
    ((foldedPage u) i).val < cut u ↔ i.val < cut u := by
  change (foldSite _ _ _).val < _ ↔ _
  rw [fold_side _ (cut_bounds u).2, cut_side, fold_side _ (cut_bounds u).2]

/-- Reflect the folded pages, then recover the arch from the last prefix site. -/
def rainbowFoldInvolution (u : RightMarkedDiagram m) : RightMarkedDiagram m := by
  let Q := foldedPage u
  let q := lastPrefix u
  let p := Q q
  have hd : cut u ≤ Q.defect.val := by
    apply Nat.le_of_not_gt
    change ¬ (foldSite m (cut u) u.1.1.1.defect).val < cut u
    rw [fold_side _ (cut_bounds u).2]
    have h := u.2.2
    change _ < _ at h
    simp only [cut, Fin.lt_def] at *
    omega
  have hp : p.val < cut u := (fold_cut_side u q).2 (Nat.lt_succ_self _)
  have hpq : p < q := by
    have hn : p ≠ q := fun h ↦ by
      have := congrArg Fin.val ((Q.fixed_iff q).1 h)
      change q.val + 1 ≤ Q.defect.val at hd
      omega
    change p.val < q.val
    change p.val < q.val + 1 at hp
    have := fun (he : p.val = q.val) ↦ hn (Fin.ext he)
    omega
  have he : Q p = q := Q.apply_apply q
  refine ⟨(foldedDisk u, p), ?_⟩
  change Q.isExteriorArch p (Q p) ∧ Q p < Q.defect
  rw [he]
  refine ⟨⟨hpq, he, ?_⟩, hd⟩
  intro a ha
  have h := (fold_cut_side u a).2 (lt_trans ha hp)
  exact Nat.not_lt_of_ge (Nat.le_of_lt_succ h)

private theorem fold_cut_eq (u : RightMarkedDiagram m) :
    cut (rainbowFoldInvolution u) = cut u := by
  change ((foldedPage u) ((foldedPage u) (lastPrefix u))).val + 1 = _
  rw [NCDefectMatching.apply_apply]
  rfl

/-- Unfolding recovers the original cut after reflection. -/
theorem rainbowFoldInvolution_cut (u : RightMarkedDiagram m) :
    let v := rainbowFoldInvolution u
    (v.1.1.1 v.1.2).val + 1 = (u.1.1.1 u.1.2).val + 1 := fold_cut_eq u

private theorem fold_page_twice (u : RightMarkedDiagram m) (i : Site m) :
    foldedPage (rainbowFoldInvolution u) i = u.1.1.1 i := by
  change foldSite _ _ (foldSite _ _ (u.1.1.1 (foldSite _ _ (foldSite _ _ i)))) = _
  rw [fold_cut_eq, fold_site_inv, fold_site_inv]

/-- Applying the reflection twice restores the upper matching and the marked arch. -/
theorem rainbowFoldInvolution_involutive :
    Function.Involutive (@rainbowFoldInvolution m) := by
  intro u
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    apply NCDefectMatching.ext (funext (fold_page_twice u))
    change foldSite _ _ (foldSite _ _ _) = _
    rw [fold_cut_eq, fold_site_inv]
  · change foldedPage (rainbowFoldInvolution u) (lastPrefix (rainbowFoldInvolution u)) = _
    rw [fold_page_twice]
    change u.1.1.1 ((foldedPage u) ((foldedPage u) (lastPrefix u))) = _
    rw [NCDefectMatching.apply_apply]
    exact u.1.1.1.apply_apply _

private theorem all_fixed_of_connected {α : Type*} {f g h : α → α}
    (hc : IsOverlayConnected f g) (hf : Function.Commute h f) (hg : Function.Commute h g)
    (x : α) (hx : h x = x) (y : α) : h y = y := by
  induction hc x y with
  | refl => exact hx
  | tail _ step ih =>
    rcases step with rfl | rfl
    · rw [hf _, ih]
    · rw [hg _, ih]

/-- The midpoint is fixed and the reflection moves some site in every order at least two.
Connectivity therefore prevents the reflected upper page from coinciding with the original. -/
theorem rainbowFoldInvolution_ne (hm : 2 ≤ m) (u : RightMarkedDiagram m) :
    rainbowFoldInvolution u ≠ u := by
  intro eq
  let k := cut u
  let f := foldSite m k
  have hQ (i : Site m) : foldedPage u i = u.1.1.1 i :=
    congrArg (fun v : RightMarkedDiagram m ↦ v.1.1.1 i) eq
  have hc : Function.Commute f u.1.1.1 := by
    intro i
    have := hQ (f i)
    change f (u.1.1.1 (foldSite m k (foldSite m k i))) = _ at this
    rwa [fold_site_inv] at this
  let mid : Site m := ⟨m, by omega⟩
  have hmid : f mid = mid := by
    apply Fin.ext
    simp only [f, mid, foldSite]
    split_ifs <;> omega
  have hall := all_fixed_of_connected u.1.1.2 hc (fold_rainbow k) mid hmid
  have hz := congrArg Fin.val (hall ⟨0, by omega⟩)
  have ho := congrArg Fin.val (hall ⟨1, by omega⟩)
  have hk : 2 ≤ k ∧ k ≤ 2 * m := cut_bounds u
  simp only [f, foldSite] at hz ho
  split_ifs at hz ho <;> omega

/-- The fold pairs the normalized diagrams carrying an avoiding exterior mark. -/
theorem markedDiagram_card_even (m : ℕ) (hm : 2 ≤ m) : Fintype.card (MarkedDiagram m) % 2 = 0 := by
  rw [Fintype.card_congr (markedDiagramEquivRight m (by omega))]
  exact card_mod_two_of_free_involution _ rainbowFoldInvolution_involutive
    (rainbowFoldInvolution_ne hm)

/-- The single marked disk on three sites. -/
theorem markedDiagram_card_one : Fintype.card (MarkedDiagram 1) = 1 := by decide

/-- After cancelling marked arches only covered defects contribute to the odd shift. -/
theorem normDisk_succ_card_mod_two_eq_unexposed (m : ℕ) (hm : 2 ≤ m) :
    Fintype.card (NormDisk (m + 1)) ≡ Fintype.card (NormUnexposed m) [MOD 2] := by
  have h := normDisk_succ_card_mod_two m (by omega)
  have he := markedDiagram_card_even m hm
  unfold Nat.ModEq at *
  omega

/-! ## Restriction to a perfect prefix and a one-defect suffix -/

variable {a b : ℕ}

private abbrev LSite (a : ℕ) := Fin (2 * a)
private def incL (b : ℕ) (i : LSite a) : Site (a + b) := ⟨i.val, by omega⟩
private def incR (a : ℕ) (i : Site b) : Site (a + b) := ⟨2 * a + i.val, by omega⟩

@[local grind =] private theorem incL_val (i : LSite a) : (incL b i).val = i.val := rfl
@[local grind =] private theorem incR_val (i : Site b) : (incR a i).val = 2 * a + i.val := rfl

private theorem cutCases (i : Site (a + b)) :
    (∃ j : LSite a, i = incL b j) ∨ ∃ j : Site b, i = incR a j := by
  by_cases h : i.val < 2 * a
  · exact .inl ⟨⟨i.val, h⟩, rfl⟩
  · exact .inr ⟨⟨i.val - 2 * a, by omega⟩, Fin.ext (by dsimp [incR]; omega)⟩

/-- Juxtapose the perfect prefix and the one-defect suffix with their common cut. -/
def rainbowCutUnion (P : NCMatching a) (Q : NCDefectMatching b) (i : Fin (2 * (a + b) + 1)) :
    Fin (2 * (a + b) + 1) :=
  if h : i.val < 2 * a then incL b (P ⟨i.val, h⟩)
  else incR a (Q ⟨i.val - 2 * a, by omega⟩)

@[local grind =] private theorem unionL (P : NCMatching a) (Q : NCDefectMatching b) (j : LSite a) :
    rainbowCutUnion P Q (incL b j) = incL b (P j) := by
  simp [rainbowCutUnion, incL, j.isLt]

@[local grind =] private theorem unionR (P : NCMatching a) (Q : NCDefectMatching b) (j : Site b) :
    rainbowCutUnion P Q (incR a j) = incR a (Q j) := by
  simp [rainbowCutUnion, incR]

private def jointPage (P : NCMatching a) (Q : NCDefectMatching b) : NCDefectMatching (a + b) where
  toFun := rainbowCutUnion P Q
  defect := incR a Q.defect
  involutive i := by
    rcases cutCases i with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · simp only [unionL, P.involutive j]
    · simp only [unionR, Q.apply_apply]
  fixed_iff i := by
    rcases cutCases i with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have := P.no_fixed j
      grind
    · have := Q.fixed_iff j
      grind
  noncrossing x y _ _ hxy hyz hzw hxz hyw := by
    subst_vars
    rcases cutCases x with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      rcases cutCases y with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;> try grind
    · have := P.noncrossing i j (P i) (P j)
      grind
    · have := Q.noncrossing i j (Q i) (Q j)
      grind

/-- A fixed-cut pair, constrained only by connectivity of its juxtaposition with the rainbow. -/
def RainbowCutPair (a b : ℕ) := { pq : NCMatching a × NCDefectMatching b //
  IsOverlayConnected (rainbowCutUnion pq.1 pq.2) (oddRainbow (a + b)) }
  deriving Fintype, DecidableEq

/-- The fiber in which the marked arch ends at the last of the first `2 * a` sites. -/
def RightMarkedCut (a b : ℕ) := { u : RightMarkedDiagram (a + b) //
  (u.1.1.1 u.1.2).val + 1 = 2 * a }
  deriving Fintype, DecidableEq

/-- Every oriented mark specifies a unique positive half-prefix length at most the order. -/
theorem rightMarked_existsUnique_cut (u : RightMarkedDiagram m) :
    ∃! a, (1 ≤ a ∧ a ≤ m) ∧ (u.1.1.1 u.1.2).val + 1 = 2 * a := by
  obtain ⟨hl, hr⟩ := cut_bounds u
  have he := rightMarked_cut_even u
  change cut u % 2 = 0 at he
  refine ⟨cut u / 2, ?_, ?_⟩
  · change (1 ≤ cut u / 2 ∧ cut u / 2 ≤ m) ∧ cut u = 2 * (cut u / 2)
    omega
  · rintro j ⟨_, hj⟩
    change cut u = 2 * j at hj
    omega

/-- Each fixed cut separately has even cardinality from order two onwards. -/
theorem rightMarkedCut_card_even (a b : ℕ) (hm : 2 ≤ a + b) :
    Fintype.card (RightMarkedCut a b) % 2 = 0 := by
  let f (u : RightMarkedCut a b) : RightMarkedCut a b :=
    ⟨rainbowFoldInvolution u.1, (fold_cut_eq u.1).trans u.2⟩
  exact card_mod_two_of_free_involution f
    (fun u ↦ Subtype.ext (rainbowFoldInvolution_involutive u.1))
    (fun u h ↦ rainbowFoldInvolution_ne hm u.1 (congrArg Subtype.val h))

private def assemble (ha : 1 ≤ a) (v : RainbowCutPair a b) : RightMarkedCut a b := by
  let P := v.1.1
  let Q := v.1.2
  let j : LSite a := ⟨2 * a - 1, by omega⟩
  let p := incL b (P j)
  let q := incL b j
  let U := jointPage P Q
  have hq : U p = q := by change rainbowCutUnion P Q (incL b (P j)) = _; rw [unionL, P.involutive]
  have hpq : p < q := by
    have := P.no_fixed j
    have hj : j.val = 2 * a - 1 := rfl
    change (P j).val < j.val
    grind
  let d : DiskDiagram (a + b) := ⟨U, v.2⟩
  refine ⟨⟨(d, p), ?_⟩, ?_⟩
  · change U.isExteriorArch p (U p) ∧ U p < incR a Q.defect
    rw [hq]
    refine ⟨⟨hpq, hq, ?_⟩, by change j.val < 2 * a + Q.defect.val; omega⟩
    intro i hi
    rcases cutCases i with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · change ¬ q < rainbowCutUnion P Q (incL b k)
      rw [unionL]
      change ¬ 2 * a - 1 < (P k).val
      omega
    · change 2 * a + k.val < (P j).val at hi
      omega
  · change (U p).val + 1 = 2 * a
    rw [hq]
    change 2 * a - 1 + 1 = 2 * a
    omega

private theorem assemble_inj (ha : 1 ≤ a) : Function.Injective (@assemble a b ha) := by
  intro v w hw
  have h (i : Site (a + b)) := congrArg (fun u : RightMarkedCut a b ↦ u.1.1.1.1 i) hw
  change ∀ i, rainbowCutUnion v.1.1 v.1.2 i = rainbowCutUnion w.1.1 w.1.2 i at h
  apply Subtype.ext
  apply Prod.ext
  · apply NCMatching.ext
    funext j
    have hl := congrArg Fin.val (h (incL b j))
    exact Fin.ext (by simpa only [unionL, incL_val] using hl)
  · have he (j) : v.1.2 j = w.1.2 j := by
      have hr := congrArg Fin.val (h (incR a j))
      simp only [unionR, incR_val, Nat.add_right_inj] at hr
      exact Fin.ext hr
    apply NCDefectMatching.ext (funext he)
    apply (w.1.2.fixed_iff _).1
    rw [← he, (v.1.2.fixed_iff _).2 rfl]

private theorem assemble_surj (ha : 1 ≤ a) : Function.Surjective (@assemble a b ha) := by
  intro u
  let U := u.1.1.1.1
  have hk : cut u.1 = 2 * a := u.2
  have side (i : Site (a + b)) : (U i).val < 2 * a ↔ i.val < 2 * a := hk ▸ cut_side u.1 i
  have hd : 2 * a ≤ U.defect.val := by
    have hright : (U u.1.1.2).val < U.defect.val := u.1.2.2
    have hcut : (U u.1.1.2).val + 1 = 2 * a := u.2
    omega
  let f (j : LSite a) : LSite a := ⟨(U (incL b j)).val, (side _).2 j.isLt⟩
  let g (j : Site b) : Site b := ⟨(U (incR a j)).val - 2 * a, by
    have := (U (incR a j)).isLt; omega⟩
  let x : Site b := ⟨U.defect.val - 2 * a, by have := U.defect.isLt; omega⟩
  have hx : incR a x = U.defect := Fin.ext (by dsimp [incR, x]; omega)
  have hl (j : LSite a) : U (incL b j) = incL b (f j) := rfl
  have hr (j : Site b) : U (incR a j) = incR a (g j) := by
    have h := side (incR a j)
    rw [incR_val] at h
    apply Fin.ext
    dsimp [g, incR_val]
    omega
  have invL (j : LSite a) := U.involutive (incL b j)
  have invR (j : Site b) := U.involutive (incR a j)
  let P : NCMatching a := {
    toFun := f
    involutive := fun j ↦ by have := invL j; grind
    no_fixed := fun j ↦ by have := U.fixed_iff (incL b j); grind
    noncrossing := fun i j _ _ hij hjk hkt hik hjt ↦ by
      subst_vars
      have := U.noncrossing (incL b i) (incL b j) (incL b (f i)) (incL b (f j))
      grind }
  let Q : NCDefectMatching b := {
    toFun := g
    defect := x
    involutive := fun j ↦ by have := invR j; grind
    fixed_iff := fun j ↦ by have := U.fixed_iff (incR a j); grind
    noncrossing := fun i j _ _ hij hjk hkt hik hjt ↦ by
      subst_vars
      have := U.noncrossing (incR a i) (incR a j) (incR a (g i)) (incR a (g j))
      grind }
  have hu : rainbowCutUnion P Q = U.toFun := by
    funext i
    rcases cutCases i with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact (unionL ..).trans (hl j).symm
    · exact (unionR ..).trans (hr j).symm
  let v : RainbowCutPair a b := ⟨(P, Q), hu ▸ u.1.1.1.2⟩
  refine ⟨v, Subtype.ext (Subtype.ext (Prod.ext (Subtype.ext ?_) ?_))⟩
  · exact NCDefectMatching.ext hu hx
  · let j : LSite a := ⟨2 * a - 1, by omega⟩
    change incL b (f j) = u.1.1.2
    rw [← hl]
    have he : incL b j = U u.1.1.2 := by
      have h := u.2
      change (U u.1.1.2).val + 1 = 2 * a at h
      exact Fin.ext (by change 2 * a - 1 = _; omega)
    rw [he, NCDefectMatching.apply_apply]

/-- At a nonempty even cut, restricting and juxtaposing the pages are mutually inverse. -/
noncomputable def rightMarkedCutEquiv (a b : ℕ) (ha : 1 ≤ a) :
    RightMarkedCut a b ≃ RainbowCutPair a b :=
  (Equiv.ofBijective (assemble ha) ⟨assemble_inj ha, assemble_surj ha⟩).symm

end ModuloFourMeanders
