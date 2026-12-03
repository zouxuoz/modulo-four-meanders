import ModuloFourMeanders.Core.Defs

/-! # Outermost rainbow rung surgery -/

namespace ModuloFourMeanders

variable {m : ℕ}

/-- Following the upper partner twice returns to the starting site. -/
@[simp] theorem NCDefectMatching.apply_apply (Q : NCDefectMatching m) (i : Fin (2 * m + 1)) :
    Q (Q i) = i := Q.involutive i

/-- Reverse the order of sites, including the unmatched site. -/
def NCDefectMatching.reverse (Q : NCDefectMatching m) : NCDefectMatching m where
  toFun i := (Q i.rev).rev
  defect := Q.defect.rev
  involutive i := by simp
  fixed_iff i := by
    rw [← Fin.rev_inj (i := i) (j := Q.defect.rev)]
    rw [← Fin.rev_inj (i := (Q i.rev).rev) (j := i)]
    simpa using Q.fixed_iff i.rev
  noncrossing a b c d hab hbc hcd hac hbd := by
    have ac : Q a.rev = c.rev := by simpa using congrArg Fin.rev hac
    have bd : Q b.rev = d.rev := by simpa using congrArg Fin.rev hbd
    exact Q.noncrossing d.rev c.rev b.rev a.rev (Fin.rev_lt_rev.mpr hcd)
      (Fin.rev_lt_rev.mpr hbc) (Fin.rev_lt_rev.mpr hab)
      (bd ▸ Q.involutive b.rev) (ac ▸ Q.involutive a.rev)

/-- Reflect a signed disk across the axis of its lower rainbow. -/
def DiskDiagram.reverse (d : DiskDiagram m) : DiskDiagram m := by
  refine ⟨d.1.reverse, ?_⟩
  have h := (isOverlayConnected_conj (Fin.revPerm (n := 2 * m + 1)) d.1 (oddRainbow m)).2 d.2
  have he : (Fin.revPerm ∘ oddRainbow m ∘ Fin.revPerm.symm) = oddRainbow m := by
    funext i
    apply Fin.ext
    change (oddRainbow m i.rev).rev.val = (oddRainbow m i).val
    simp [Fin.rev, oddRainbow]; omega
  rwa [he] at h

/-- Reversing a signed disk twice recovers both pages. -/
@[simp] theorem DiskDiagram.reverse_reverse (d : DiskDiagram m) : d.reverse.reverse = d := by
  apply Subtype.ext
  apply NCDefectMatching.ext
  · funext i
    change (d.1 i.rev.rev).rev.rev = _
    simp
  · exact Fin.rev_rev _

/-- Negation preserves exteriority and exchanges the endpoints of the arch. -/
theorem NCDefectMatching.reverse_exterior {Q : NCDefectMatching m} {p q : Fin (2 * m + 1)}
    (h : Q.isExteriorArch p q) : Q.reverse.isExteriorArch q.rev p.rev := by
  obtain ⟨hpq, he, hn⟩ := h
  refine ⟨Fin.rev_lt_rev.mpr hpq, ?_, ?_⟩
  · change (Q q.rev.rev).rev = _
    simp [← he]
  · intro a ha hc
    change p.rev < (Q a.rev).rev at hc
    have hl := Fin.rev_lt_rev.mp hc
    have hr : q < a.rev := by simpa using Fin.rev_lt_rev.mpr ha
    exact hn _ hl (by simpa using hr)

private theorem reverse_exposed' (d : DiskDiagram m) (h : d.isExposed) : d.reverse.isExposed := by
  intro a ⟨ha, hb⟩
  change a < d.1.defect.rev at ha
  change d.1.defect.rev < (d.1 a.rev).rev at hb
  exact h (d.1 a.rev) ⟨Fin.rev_lt_rev.mp hb, by
    simpa using Fin.rev_lt_rev.mpr ha⟩

/-- Reversal preserves the visibility of the unmatched site. -/
@[simp] theorem DiskDiagram.reverse_exposed (d : DiskDiagram m) :
    d.reverse.isExposed ↔ d.isExposed :=
  ⟨fun h ↦ by simpa using reverse_exposed' d.reverse h, reverse_exposed' d⟩

/-- The upper and lower defects of a nontrivial connected disk are distinct. -/
theorem DiskDiagram.defect_ne_mid (d : DiskDiagram m) (hm : 1 ≤ m) : d.1.defect.val ≠ m := by
  intro he
  apply d.2.not_both_fixed (by omega) d.1.defect
  exact ⟨(d.1.fixed_iff _).2 rfl, (oddRainbow_fixed_iff _).2 (Fin.ext he)⟩

/-- Reversal exchanges the two signs of the unmatched site. -/
theorem DiskDiagram.reverse_normalized (d : DiskDiagram m) (hm : 1 ≤ m) :
    d.reverse.isNormalized ↔ ¬ d.isNormalized := by
  have := d.defect_ne_mid hm
  change m < 2 * m + 1 - (d.1.defect.val + 1) ↔ ¬ m < d.1.defect.val
  omega

/-- Either sign of an exposed singleton supplies a boundary attachment. -/
theorem exposedDisk_card_eq_two (m : ℕ) (hm : 1 ≤ m) :
    Fintype.card (ExposedDisk m) = 2 * Fintype.card (NormExposed m) := by
  let e : ExposedDisk m ≃ Bool × NormExposed m := {
    toFun := fun ⟨d, hd⟩ ↦ if h : d.isNormalized then (true, ⟨⟨d, h⟩, hd⟩)
      else (false, ⟨⟨d.reverse, (d.reverse_normalized hm).2 h⟩, d.reverse_exposed.2 hd⟩)
    invFun := fun ⟨b, d⟩ ↦ if b then ⟨d.1.1, d.2⟩ else ⟨d.1.1.reverse, by simpa using d.2⟩
    left_inv := by rintro ⟨d, hd⟩; by_cases h : d.isNormalized <;> simp [h] <;> rfl
    right_inv := by
      rintro ⟨b, ⟨⟨d, hn⟩, hd⟩⟩
      cases b <;> simp [hn, d.reverse_normalized hm] }
  simpa using Fintype.card_congr e

/-! ## Partner equations for deleting or inserting the two extreme sites -/

private abbrev V (m : ℕ) := Fin (2 * m + 1)
private abbrev W (m : ℕ) := V (m + 1)
private def left (m : ℕ) : W m := ⟨0, by omega⟩
private def last (m : ℕ) : W m := ⟨2 * m + 2, by omega⟩
private def ins (i : V m) : W m := ⟨i.val + 1, by omega⟩
private def down (i : W m) : V m := ⟨min (i.val - 1) (2 * m), by omega⟩

@[local grind =] private theorem ins_val (i : V m) : (ins i).val = i.val + 1 := rfl
@[local grind =] private theorem left_val : (left m).val = 0 := rfl
@[local grind =] private theorem last_val : (last m).val = 2 * m + 2 := rfl

@[local grind =] private theorem down_ins (i : V m) : down (ins i) = i := by
  apply Fin.ext
  simp [down, ins]; omega

@[local grind =] private theorem ins_lt {i j : V m} : ins i < ins j ↔ i < j := by
  change i.val + 1 < j.val + 1 ↔ i.val < j.val
  omega

@[local grind .] private theorem ins_above (i : V m) : left m < ins i := Nat.zero_lt_succ _
@[local grind .] private theorem ins_below (i : V m) : ins i < last m := by
  change i.val + 1 < 2 * m + 2
  omega

@[local grind =] private theorem ins_eq {i j : V m} : ins i = ins j ↔ i = j :=
  ⟨fun h ↦ by simpa only [down_ins] using congrArg down h, congrArg ins⟩

private theorem casesSite (i : W m) :
    i = left m ∨ i = last m ∨ ∃ a : V m, i = ins a := by
  by_cases hl : i = left m
  · exact .inl hl
  by_cases hr : i = last m
  · exact .inr (.inl hr)
  right; right
  refine ⟨down i, Fin.ext ?_⟩
  simp only [Fin.ext_iff, left, last] at hl hr
  change i.val = min (i.val - 1) (2 * m) + 1
  omega

private def onSites {α : Type*} (l r : α) (f : V m → α) (i : W m) :=
  if i = left m then l else if i = last m then r else f (down i)

@[local grind =] private theorem on_left {α : Type*} (l r : α) (f : V m → α) :
    onSites l r f (left m) = l := by simp [onSites]

@[local grind =] private theorem on_last {α : Type*} (l r : α) (f : V m → α) :
    onSites l r f (last m) = r := by
  have h : last m ≠ left m := by simp [Fin.ext_iff, last, left]
  simp [onSites, h]

@[local grind =] private theorem on_ins {α : Type*} (l r : α) (f : V m → α) (a : V m) :
    onSites l r f (ins a) = f a := by
  simp [onSites, (ins_above a).ne', (ins_below a).ne, down_ins]

/-- Equations for expanding one exterior chord (or the exterior singleton when p = q). -/
private structure Rung (f : V m → V m) (g : W m → W m) (p q : V m) : Prop where
  pair : f p = q
  back : f q = p
  start : g (left m) = ins p
  stop : g (last m) = if p = q then last m else ins q
  enter : g (ins p) = left m
  leave : p ≠ q → g (ins q) = last m
  keep : ∀ i, i ≠ p → i ≠ q → g (ins i) = ins (f i)

private def extendFun (f : V m → V m) (p q : V m) : W m → W m :=
  onSites (ins p) (if p = q then last m else ins q)
    (fun i ↦ if i = p then left m else if i = q then last m else ins (f i))

private theorem extend_rung (f : V m → V m) (p q : V m) (hp : f p = q) (hq : f q = p) :
    Rung f (extendFun f p q) p q := by
  refine ⟨hp, hq, on_left .., on_last .., ?_, ?_, ?_⟩
  · simp [extendFun, on_ins]
  · intro hn
    simp [extendFun, on_ins, hn.symm]
  · intro i hip hiq
    simp [extendFun, on_ins, hip, hiq]

private theorem rung_same_upper {f : V m → V m} {g g' : W m → W m} {p q : V m}
    (h : Rung f g p q) (h' : Rung f g' p q) : g = g' := by
  funext i
  cases h; cases h'
  rcases casesSite i with rfl | rfl | ⟨a, rfl⟩ <;> grind

private theorem rung_unique {f f' : V m → V m} {g : W m → W m} {p q p' q' : V m}
    (h : Rung f g p q) (h' : Rung f' g p' q') : p = p' ∧ q = q' ∧ f = f' := by
  obtain ⟨_, _, _, _, _, _, _⟩ := h
  obtain ⟨_, _, _, _, _, _, _⟩ := h'
  have hp : p = p' := by grind
  have hq : q = q' := by grind
  refine ⟨hp, hq, funext fun i ↦ ?_⟩
  grind

private theorem extend_inv {f : V m → V m} {g : W m → W m} {p q : V m}
    (h : Rung f g p q) (hf : Function.Involutive f) : Function.Involutive g := by
  obtain ⟨_, _, _, _, _, _, _⟩ := h
  intro i
  rcases casesSite i with rfl | rfl | ⟨a, rfl⟩
  · grind
  · grind
  · have := hf a
    have := hf p
    have := hf q
    grind

private def newDefect (x p q : V m) := if p = q then last m else ins x

private theorem fixed_transport {f : V m → V m} {g : W m → W m} {p q x : V m}
    (h : Rung f g p q) (hf : ∀ i, f i = i ↔ i = x) (j : W m) :
    g j = j ↔ j = newDefect x p q := by
  obtain ⟨_, _, _, _, _, _, _⟩ := h
  rcases casesSite j with rfl | rfl | ⟨a, rfl⟩ <;> grind [newDefect]

private def Planar {α : Type*} [LT α] (f : α → α) := ∀ a b, a < b → b < f a → ¬ f a < f b

private theorem NCDefectMatching.planar (Q : NCDefectMatching m) : Planar Q.toFun :=
  fun _ _ hab hba h ↦ Q.noncrossing _ _ _ _ hab hba h rfl rfl

private theorem extend_planar {f : V m → V m} {g : W m → W m} {p q : V m}
    (h : Rung f g p q) (hpq : p ≤ q) (hf : Planar f)
    (hi : Function.Involutive f) (he : ∀ a, a < p → ¬ q < f a) : Planar g := by
  obtain ⟨hfp, hfq, hstart, hstop, henter, hleave, hkeep⟩ := h
  have hp (a) (ha : a < p) : f a < p := by
    have := hf a p
    have := he a ha
    have := hi a
    grind
  have hq (a) (ha : a < q) (hn : a ≠ p) : f a < q := by
    have := hf p a
    have := hi a
    by_cases h : a < p
    · exact lt_of_lt_of_le (hp a h) hpq
    · grind
  intro a b hab hba hh
  rcases casesSite a with rfl | rfl | ⟨i, rfl⟩ <;>
    rcases casesSite b with rfl | rfl | ⟨j, rfl⟩ <;> try grind (gen := 2)
  have := hf i j
  have := hp j
  have := hq i
  grind (gen := 2)

private theorem reduce_planar {f : V m → V m} {g : W m → W m} {p q : V m}
    (h : Rung f g p q) (hg : Planar g) (hi : Function.Involutive f) :
    p ≤ q ∧ (∀ a, a < p → ¬ q < f a) ∧ Planar f := by
  obtain ⟨_, _, _, _, _, _, _⟩ := h
  have hpq : p ≤ q := by have := hg (left m) (ins q); grind
  have leftGap (a : V m) (ha : a < p) : f a < p := by
    have := hg (left m) (ins a)
    have := hi a
    grind (gen := 2)
  have rightGap (a : V m) (ha : a < q) (hn : a ≠ p) : f a < q := by
    have := hg (ins a) (ins q)
    have := hi a
    grind (gen := 2)
  refine ⟨hpq, fun a ha ↦ not_lt_of_ge (le_trans (leftGap a ha).le hpq), ?_⟩
  intro a b hab hba hc
  have := hg (ins a) (ins b)
  have := leftGap a
  have := rightGap b
  have := hi a
  have := hi b
  grind (gen := 2)

private theorem rainbow_left : oddRainbow (m + 1) (left m) = last m := by
  apply Fin.ext
  simp [oddRainbow, left, last]; omega

private theorem rainbow_last : oddRainbow (m + 1) (last m) = left m :=
  rainbow_left ▸ oddRainbow_involutive (m + 1) (left m)

private theorem rainbow_inner (a : V m) : oddRainbow (m + 1) (ins a) = ins (oddRainbow m a) := by
  apply Fin.ext
  simp only [oddRainbow, ins]
  omega

private abbrev Reach {α : Type*} (f g : α → α) :=
  Relation.ReflTransGen (fun u v ↦ v = f u ∨ v = g u)

private theorem mapReach {α β : Type*} {f g : α → α} {f' g' : β → β} (e : α → β)
    (hf : ∀ x, Reach f' g' (e x) (e (f x))) (hg : ∀ x, Reach f' g' (e x) (e (g x)))
    {x y} (h : Reach f g x y) : Reach f' g' (e x) (e y) := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    rcases h with rfl | rfl
    · exact ih.trans (hf _)
    · exact ih.trans (hg _)

/-- Project the three-edge path to one upper edge, and expand it in the reverse direction.
When its two surviving endpoints agree, the two added sites form a terminal extension. -/
private theorem connected_rung {f : V m → V m} {g : W m → W m} {p q : V m}
    (h : Rung f g p q) : IsOverlayConnected f (oddRainbow m) ↔
      IsOverlayConnected g (oddRainbow (m + 1)) := by
  let e := onSites p q id
  have hl : e (left m) = p := on_left ..
  have hr : e (last m) = q := on_last ..
  have he (a : V m) : e (ins a) = a := on_ins ..
  let H := Reach g (oddRainbow (m + 1))
  have top (i : W m) : H i (g i) := .single (.inl rfl)
  have bot (i : W m) : H i (oddRainbow (m + 1) i) := .single (.inr rfl)
  have l : H (left m) (ins p) := h.start ▸ top _
  have l' : H (ins p) (left m) := h.enter ▸ top _
  have bridge : H (left m) (last m) := rainbow_left ▸ bot _
  have bridge' : H (last m) (left m) := rainbow_last ▸ bot _
  have r : H (last m) (ins q) ∧ H (ins q) (last m) := by
    by_cases eq : p = q
    · rw [← eq]
      exact ⟨bridge'.trans l, l'.trans bridge⟩
    · exact ⟨(by simpa [h.stop, eq] using top (last m)), h.leave eq ▸ top _⟩
  constructor
  · intro hc
    have via (i : W m) : H i (ins (e i)) ∧ H (ins (e i)) i := by
      rcases casesSite i with rfl | rfl | ⟨a, rfl⟩
      · rw [hl]; exact ⟨l, l'⟩
      · rw [hr]; exact r
      · rw [he]; exact ⟨.refl, .refl⟩
    intro x y
    apply (via x).1.trans
    apply Relation.ReflTransGen.trans _ (via y).2
    apply mapReach ins _ _ (hc _ _)
    · intro i
      by_cases hp : i = p
      · subst i
        rw [h.pair]
        exact (l'.trans bridge).trans r.1
      by_cases hq : i = q
      · subst i
        rw [h.back]
        exact (r.2.trans bridge').trans l
      exact h.keep i hp hq ▸ top _
    · intro i
      exact rainbow_inner i ▸ bot _
  · intro hc x y
    rw [← he x, ← he y]
    apply mapReach e _ _ (hc _ _)
    · intro i
      rcases casesSite i with rfl | rfl | ⟨a, rfl⟩
      · rw [h.start, hl, he]
      · rw [h.stop, hr]; split
        · rw [hr]
        · rw [he]
      · rw [he]
        by_cases hp : a = p
        · subst a; rw [h.enter, hl]
        by_cases hq : a = q
        · subst a; rw [h.leave (Ne.symm hp), hr]
        rw [h.keep a hp hq, he]
        exact .single (.inl rfl)
    · intro i
      rcases casesSite i with rfl | rfl | ⟨a, rfl⟩
      · rw [rainbow_left, hl, hr]; exact .single (.inl h.pair.symm)
      · rw [rainbow_last, hl, hr]; exact .single (.inl h.back.symm)
      · rw [rainbow_inner, he, he]; exact .single (.inr rfl)

/-! ## Expansion at an exterior chord or an exposed singleton -/

private def Attach (m : ℕ) := { dp : DiskDiagram m × V m //
  let Q := dp.1.1
  let p := dp.2
  p ≤ Q p ∧ (∀ a, a < p → ¬ Q p < Q a) ∧ (p ≠ Q p → dp.1.isNormalized) }

private def grow (u : Attach m) : NormDisk (m + 1) := by
  let Q := u.1.1.1
  let p := u.1.2
  let q := Q p
  let g := extendFun Q p q
  have h : Rung Q.toFun g p q := extend_rung Q p q rfl (Q.involutive p)
  have hp := extend_planar h u.2.1 Q.planar Q.involutive u.2.2.1
  let G : NCDefectMatching (m + 1) := {
    toFun := g
    defect := newDefect Q.defect p q
    involutive := extend_inv h Q.involutive
    fixed_iff := fixed_transport h Q.fixed_iff
    noncrossing := fun a b _ _ hab hbc hcd hac hbd ↦
      hp a b hab (hac ▸ hbc) (hac ▸ hbd ▸ hcd) }
  refine ⟨⟨G, (connected_rung h).1 u.1.1.2⟩, ?_⟩
  change m + 1 < (newDefect Q.defect p q).val
  by_cases he : p = q
  · simp only [newDefect, he, ite_true, last_val]
    omega
  · have hn : m < Q.defect.val := u.2.2.2 he
    simp only [newDefect, he, ite_false, ins_val]
    omega

private theorem grow_spec (u : Attach m) :
    Rung u.1.1.1.toFun (grow u).1.1.toFun u.1.2 (u.1.1.1 u.1.2) :=
  extend_rung _ _ _ rfl (u.1.1.1.involutive _)

private theorem NCDefectMatching.eq_of_fun {Q P : NCDefectMatching m} (h : Q.toFun = P.toFun) :
    Q = P := by
  apply NCDefectMatching.ext h
  apply (P.fixed_iff _).1
  rw [← h]
  exact (Q.fixed_iff _).2 rfl

private theorem grow_injective : Function.Injective (@grow m) := by
  intro a b hab
  have hh := grow_spec b
  rw [← hab] at hh
  obtain ⟨hp, _, hf⟩ := rung_unique (grow_spec a) hh
  exact Subtype.ext (Prod.ext (Subtype.ext (NCDefectMatching.eq_of_fun hf)) hp)

private theorem reduce_inv {f : V m → V m} {g : W m → W m} {p q : V m}
    (h : Rung f g p q) (hg : Function.Involutive g) : Function.Involutive f := by
  obtain ⟨_, _, _, _, _, _, _⟩ := h
  intro i
  have := hg (ins i)
  have := hg (ins (f i))
  grind (gen := 3)

private theorem extract_rung (D : NormDisk (m + 1)) :
    ∃ p q f, Rung f D.1.1.toFun p q := by
  let G := D.1.1
  have hn : m + 1 < G.defect.val := D.2
  have hll : G (left m) ≠ left m := by
    intro h
    have := congrArg Fin.val ((G.fixed_iff _).1 h)
    change 0 = G.defect.val at this
    omega
  have hlr : G (left m) ≠ last m := by
    intro h
    have hne : left m ≠ last m := by simp [left, last, Fin.ext_iff]
    have := D.1.2.card_eq_two_of_shared G.involutive (oddRainbow_involutive _) hne h rainbow_left
    omega
  obtain ⟨p, hp⟩ := ((casesSite (G (left m))).resolve_left hll).resolve_left hlr
  have hgp : G (ins p) = left m := hp ▸ G.involutive _
  have hrl : G (last m) ≠ left m := fun h ↦ hlr (h ▸ G.involutive _)
  obtain ⟨q, hq, hq'⟩ : ∃ q, G (last m) = (if p = q then last m else ins q) ∧
      (p ≠ q → G (ins q) = last m) := by
    rcases (casesSite (G (last m))).resolve_left hrl with h | ⟨q, he⟩
    · exact ⟨p, by simpa using h, by simp⟩
    · have hne : p ≠ q := by
        intro eq
        have hh := G.involutive.injective (hp.trans ((congrArg ins eq).trans he.symm))
        have := congrArg Fin.val hh
        simp [left, last] at this
      exact ⟨q, by simpa [hne] using he, fun _ ↦ he ▸ G.involutive _⟩
  let f (a : V m) := if a = p then q else if a = q then p else down (G (ins a))
  refine ⟨p, q, f, by simp [f], by by_cases h : q = p <;> simp [f, h], hp, hq, hgp, hq', ?_⟩
  intro a hap haq
  have hgl : G (ins a) ≠ left m := by
    intro hg
    have := hg ▸ G.involutive (ins a)
    grind
  have hgr : G (ins a) ≠ last m := by
    intro hg
    have := hg ▸ G.involutive (ins a)
    grind
  obtain ⟨b, hb⟩ := ((casesSite (G (ins a))).resolve_left hgl).resolve_left hgr
  change G (ins a) = ins (f a)
  simp [f, hap, haq, hb, down_ins]

private theorem reduced_defect (D : NormDisk (m + 1)) {p q : V m} {f : V m → V m}
    (h : Rung f D.1.1.toFun p q) :
    ∃ x, (∀ a, f a = a ↔ a = x) ∧ (p ≠ q → m < x.val) := by
  let G := D.1.1
  have hfix (j : W m) : G j = j ↔ j = G.defect := G.fixed_iff j
  obtain ⟨hfp, hfq, hl, hr, hp, hq, hk⟩ := h
  change G _ = _ at hl hr hp
  change p ≠ q → G _ = _ at hq
  change ∀ a, a ≠ p → a ≠ q → G (ins a) = ins (f a) at hk
  by_cases he : p = q
  · have hdef : last m = G.defect := (hfix _).1 (by simpa [he] using hr)
    refine ⟨p, fun a ↦ ?_, by simp [he]⟩
    have := hfix (ins a)
    grind (gen := 2)
  · have hn : m + 1 < G.defect.val := D.2
    have hgl : G.defect ≠ left m := by grind
    have hgr : G.defect ≠ last m := by have := hfix (last m); grind
    obtain ⟨x, hx⟩ := ((casesSite G.defect).resolve_left hgl).resolve_left hgr
    refine ⟨x, fun a ↦ ?_, fun _ ↦ ?_⟩
    · have := hfix (ins a)
      grind (gen := 2)
    · rw [hx, ins_val] at hn
      omega

private theorem grow_surjective : Function.Surjective (@grow m) := by
  intro D
  obtain ⟨p, q, f, h⟩ := extract_rung D
  have hinv := reduce_inv h D.1.1.involutive
  obtain ⟨hpq, he, hnc⟩ := reduce_planar h D.1.1.planar hinv
  obtain ⟨x, hfix, hn⟩ := reduced_defect D h
  let Q : NCDefectMatching m := {
    toFun := f
    defect := x
    involutive := hinv
    fixed_iff := hfix
    noncrossing := fun a b _ _ hab hbc hcd hac hbd ↦
      hnc a b hab (hac ▸ hbc) (hac ▸ hbd ▸ hcd) }
  let d : DiskDiagram m := ⟨Q, (connected_rung h).2 D.1.2⟩
  let u : Attach m := ⟨(d, p), by
    change p ≤ f p ∧ (∀ a, a < p → ¬ f p < f a) ∧ (p ≠ f p → m < x.val)
    rw [h.pair]
    exact ⟨hpq, he, hn⟩⟩
  refine ⟨u, Subtype.ext (Subtype.ext (NCDefectMatching.eq_of_fun ?_))⟩
  have hu := grow_spec u
  change Rung f (grow u).1.1.toFun p (f p) at hu
  rw [h.pair] at hu
  exact rung_same_upper hu h

/-- In a covered disk exactly one exterior arch covers its defect. -/
theorem DiskDiagram.existsUnique_covering_arch (d : DiskDiagram m) (hu : ¬ d.isExposed) :
    ∃! p, d.1.isExteriorArch p (d.1 p) ∧ p < d.1.defect ∧ d.1.defect < d.1 p := by
  classical
  let s := Finset.univ.filter (fun a ↦ a < d.1.defect ∧ d.1.defect < d.1 a)
  have hs (a) : a ∈ s ↔ a < d.1.defect ∧ d.1.defect < d.1 a := by simp [s]
  obtain ⟨a, ha⟩ : ∃ a, a < d.1.defect ∧ d.1.defect < d.1 a := by
    simpa [DiskDiagram.isExposed] using hu
  have hne : s.Nonempty := ⟨a, (hs a).2 ha⟩
  let p := s.min' hne
  have hmin (i) (hi : i ∈ s) : p ≤ i := s.min'_le i hi
  obtain ⟨hp, hq⟩ := (hs p).1 (s.min'_mem hne)
  refine ⟨p, ⟨⟨hp.trans hq, rfl, ?_⟩, hp, hq⟩, ?_⟩
  · intro b hb hc
    exact (not_le_of_gt hb) (hmin _ ((hs b).2 ⟨hb.trans hp, hq.trans hc⟩))
  · rintro b ⟨he, hb, hc⟩
    have hle := hmin b ((hs b).2 ⟨hb, hc⟩)
    by_contra hn
    have hpb := lt_of_le_of_ne hle (Ne.symm hn)
    have hnc := d.1.planar p b hpb (hb.trans hq)
    have houter := he.2.2 p hpb
    exact hn (d.1.involutive.injective (le_antisymm (le_of_not_gt hnc) (le_of_not_gt houter)))

private noncomputable def coveringMark (u : NormUnexposed m) : V m :=
  (u.1.1.existsUnique_covering_arch u.2).exists.choose

private theorem covering_spec (u : NormUnexposed m) :
    let p := coveringMark u
    let Q := u.1.1.1
    Q.isExteriorArch p (Q p) ∧ p < Q.defect ∧ Q.defect < Q p :=
  (u.1.1.existsUnique_covering_arch u.2).exists.choose_spec

private theorem covering_unique (u : NormUnexposed m) (p : V m)
    (h : u.1.1.1.isExteriorArch p (u.1.1.1 p) ∧
      p < u.1.1.1.defect ∧ u.1.1.1.defect < u.1.1.1 p) : coveringMark u = p :=
  (u.1.1.existsUnique_covering_arch u.2).unique (covering_spec u) h

private abbrev Pieces (m : ℕ) := (MarkedDiagram m ⊕ NormUnexposed m) ⊕ ExposedDisk m

private def classify (u : Attach m) : Pieces m := by
  let d := u.1.1
  let p := u.1.2
  let Q := d.1
  by_cases h : p = Q p
  · have hx : p = Q.defect := (Q.fixed_iff p).1 h.symm
    refine .inr ⟨d, ?_⟩
    intro a ⟨ha, hb⟩
    apply u.2.2.1 a
    · change a < p; rwa [hx]
    · change Q p < Q a; rwa [← h, hx]
  · let n : NormDisk m := ⟨d, u.2.2.2 h⟩
    have he : Q.isExteriorArch p (Q p) := ⟨lt_of_le_of_ne u.2.1 h, rfl, u.2.2.1⟩
    by_cases hc : p < Q.defect ∧ Q.defect < Q p
    · exact .inl (.inr ⟨n, fun hh ↦ hh p hc⟩)
    · exact .inl (.inl ⟨(n, p), he, hc⟩)

private noncomputable def attachment : Pieces m → Attach m
  | .inl (.inl u) => ⟨(u.1.1.1, u.1.2), u.2.1.1.le, u.2.1.2.2, fun _ ↦ u.1.1.2⟩
  | .inl (.inr u) => ⟨(u.1.1, coveringMark u), (covering_spec u).1.1.le,
      (covering_spec u).1.2.2, fun _ ↦ u.1.2⟩
  | .inr ⟨d, hd⟩ => ⟨(d, d.1.defect), by
      dsimp only
      rw [(d.1.fixed_iff _).2 rfl]
      exact ⟨le_rfl, fun a ha hc ↦ hd a ⟨ha, hc⟩, fun h ↦ (h rfl).elim⟩⟩

private noncomputable def attachEquiv (m : ℕ) : Attach m ≃ Pieces m where
  toFun := classify
  invFun := attachment
  left_inv := by
    rintro ⟨⟨d, p⟩, hp, he, hn⟩
    by_cases h : p = d.1 p
    · apply Subtype.ext
      simp only [classify, iff_true_intro h, dite_true, attachment]
      exact Prod.ext rfl ((d.1.fixed_iff _).1 h.symm).symm
    by_cases hc : p < d.1.defect ∧ d.1.defect < d.1 p
    · apply Subtype.ext
      simp only [classify, h, hc, dite_false, dite_true, attachment, Prod.mk.injEq, true_and]
      exact covering_unique _ p ⟨⟨lt_of_le_of_ne hp h, rfl, he⟩, hc⟩
    · simp [classify, h, hc, attachment]
      rfl
  right_inv := by
    rintro ((u | u) | u)
    · obtain ⟨⟨n, p⟩, he, hc⟩ := u
      simp [attachment, classify, he.1.ne, hc]
      rfl
    · have h := (covering_spec u).1.1.ne
      have hc := (covering_spec u).2
      simp [attachment, classify, h, hc]
      rfl
    · obtain ⟨d, hd⟩ := u
      simp [attachment, classify, (d.1.fixed_iff _).2 rfl]

/-- Delete the extreme sites. Their two upper partners become an exterior chord,
or the surviving partner becomes the exposed singleton when the right site was unmatched. -/
noncomputable def normDiskSuccEquiv (m : ℕ) :
    NormDisk (m + 1) ≃ (MarkedDiagram m ⊕ NormUnexposed m) ⊕ ExposedDisk m :=
  (Equiv.ofBijective grow ⟨grow_injective, grow_surjective⟩).symm.trans (attachEquiv m)

/-- The boundary branch attaches the left endpoint to the old singleton and makes the
new right endpoint the defect. Site coordinates on the smaller disk increase by one. -/
theorem normDiskSuccEquiv_boundary_sites (e : ExposedDisk m) :
    let D := (normDiskSuccEquiv m).symm (.inr e)
    D.1.1.defect.val = 2 * m + 2 ∧ (D.1.1 0).val = e.1.1.defect.val + 1 := by
  let u := attachment (.inr e)
  change (grow u).1.1.defect.val = _ ∧ ((grow u).1.1 (left m)).val = _
  refine ⟨?_, congrArg Fin.val (grow_spec u).start⟩
  change (newDefect e.1.1.defect e.1.1.defect (e.1.1 e.1.1.defect)).val = _
  simp [newDefect, (e.1.1.fixed_iff _).2 rfl, last_val]

private theorem ordinary_sites (u : Attach m) (h : u.1.2 ≠ u.1.1.1 u.1.2) :
    (grow u).1.1.defect.val = u.1.1.1.defect.val + 1 ∧
    ((grow u).1.1 (left m)).val = u.1.2.val + 1 ∧
    ((grow u).1.1 (last m)).val = (u.1.1.1 u.1.2).val + 1 := by
  refine ⟨?_, congrArg Fin.val (grow_spec u).start, ?_⟩
  · change (newDefect _ _ _).val = _
    simp [newDefect, h, ins_val]
  · rw [(grow_spec u).stop]
    simp [h, ins_val]

/-- The two extreme sites split the marked avoiding arch, in increasing endpoint order. -/
theorem normDiskSuccEquiv_marked_sites (v : MarkedDiagram m) :
    let D := (normDiskSuccEquiv m).symm (.inl (.inl v))
    let Q := v.1.1.1.1
    let p := v.1.2
    D.1.1.defect.val = Q.defect.val + 1 ∧ (D.1.1 0).val = p.val + 1 ∧
      (D.1.1 ⟨2 * m + 2, by omega⟩).val = (Q p).val + 1 :=
  ordinary_sites (attachment (.inl (.inl v))) v.2.1.1.ne

/-- The ordinary unmarked branch splits precisely the exterior arch covering the singleton. -/
theorem normDiskSuccEquiv_unexposed_sites (v : NormUnexposed m) :
    let D := (normDiskSuccEquiv m).symm (.inl (.inr v))
    let Q := v.1.1.1
    ∃ p, Q.isExteriorArch p (Q p) ∧ p < Q.defect ∧ Q.defect < Q p ∧
      D.1.1.defect.val = Q.defect.val + 1 ∧ (D.1.1 0).val = p.val + 1 ∧
      (D.1.1 ⟨2 * m + 2, by omega⟩).val = (Q p).val + 1 :=
  ⟨coveringMark v, (covering_spec v).1, (covering_spec v).2.1, (covering_spec v).2.2,
    ordinary_sites (attachment (.inl (.inr v))) (covering_spec v).1.1.ne⟩

/-- The three pieces of outermost-rung deletion counted without signs or residues. -/
theorem normDisk_succ_card_eq (m : ℕ) (_hm : 1 ≤ m) :
    Fintype.card (NormDisk (m + 1)) = Fintype.card (MarkedDiagram m) +
      Fintype.card (NormUnexposed m) + Fintype.card (ExposedDisk m) := by
  simpa only [Fintype.card_sum] using Fintype.card_congr (normDiskSuccEquiv m)

/-- Both signs of the exposed defect occur in the boundary piece. -/
theorem normDisk_succ_card_eq_two (m : ℕ) (hm : 1 ≤ m) :
    Fintype.card (NormDisk (m + 1)) = Fintype.card (MarkedDiagram m) +
      Fintype.card (NormUnexposed m) + 2 * Fintype.card (NormExposed m) := by
  rw [normDisk_succ_card_eq m hm, exposedDisk_card_eq_two m hm]

/-- The two signed boundary attachments cancel modulo two. -/
theorem normDisk_succ_card_mod_two (m : ℕ) (hm : 1 ≤ m) :
    Fintype.card (NormDisk (m + 1)) ≡
      Fintype.card (MarkedDiagram m) + Fintype.card (NormUnexposed m) [MOD 2] := by
  rw [normDisk_succ_card_eq_two m hm]
  unfold Nat.ModEq
  omega

end ModuloFourMeanders
