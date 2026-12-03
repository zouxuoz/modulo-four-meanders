import ModuloFourMeanders.Mod4.EvenSemi

/-! # Open meanders and marked exterior arches

Deleting one site from both pages of a closed pair gives an odd open path. Cutting an
exterior lower arch gives an even open path. Reversal on marked closed pairs folds its
fixed points to open paths on half as many sites, yielding the open parity law.

An exterior arch marks a cut after an even number of sites. The final cut accounts for
the closed count. For every proper cut we center the two consecutive blocks on the two
reflection axes. Block exchange then acts by a half-turn and block reversal by reflection.
Their fixed sets give the two reductions modulo four.
-/

namespace ModuloFourMeanders

/-- The number of exterior arches, indexed by their left endpoints. -/
def NCMatching.exteriorArchCount {m : ℕ} (P : NCMatching m) : ℕ :=
  (Finset.univ.filter fun p : Fin (2 * m) ↦ P.isExteriorArch p (P p)).card

/-- An ordinary arch of a partial page which is enclosed by no other arch. -/
def NCPartialMatching.isExteriorArch {N : ℕ} (P : NCPartialMatching N) (p q : Fin N) : Prop :=
  p < q ∧ P p = q ∧ ∀ a, a < p → ¬ (q < P a)

instance {N : ℕ} (P : NCPartialMatching N) (p q : Fin N) :
    Decidable (P.isExteriorArch p q) := by
  unfold NCPartialMatching.isExteriorArch
  infer_instance

/-- The number of ordinary exterior arches on a partial page. -/
def NCPartialMatching.exteriorArchCount {N : ℕ} (P : NCPartialMatching N) : ℕ :=
  (Finset.univ.filter fun p : Fin N ↦ P.isExteriorArch p (P p)).card

/-- A connected closed pair marked at an exterior arch of the lower page. -/
def MarkedClosedMeander (m : ℕ) := { x : ClosedMeander m × Fin (2 * m) //
  x.1.1.2.isExteriorArch x.2 (x.1.1.2 x.2) }
  deriving Fintype, DecidableEq

/-- Sum of the two pages' exterior arch counts over open paths of even order. -/
def openExteriorWeight (h : ℕ) : ℕ :=
  if h = 0 then 0 else ∑ x : OpenMeander (2 * h),
    (x.1.1.exteriorArchCount + x.1.2.exteriorArchCount)

/-- There is one open meander on a single site. -/
theorem openMeanderCount_one : openMeanderCount 1 = 1 := by decide +kernel

/-- There is one open meander on two sites. -/
theorem openMeanderCount_two : openMeanderCount 2 = 1 := by decide +kernel

/-- There are two open meanders on three sites. -/
theorem openMeanderCount_three : openMeanderCount 3 = 2 := by decide +kernel

/-- There are three open meanders on four sites. -/
theorem openMeanderCount_four : openMeanderCount 4 = 3 := by decide +kernel

private def fullPage {m : ℕ} (P : NCMatching m) : NCPartialMatching (2 * m) :=
  ⟨P, P.involutive, P.noncrossing, fun _ x _ _ ↦ P.no_fixed x⟩

private theorem no_defects {m : ℕ} (P : NCMatching m) : (fullPage P).defectCount = 0 := by
  simp [NCPartialMatching.defectCount, fullPage, P.no_fixed]

private theorem fixedSet {N : ℕ} (P : NCPartialMatching N) {a b : Fin N}
    (hab : a < b) (h : ∀ i, P i = i ↔ i = a ∨ i = b) : P.defectCount = 2 := by
  have he : (Finset.univ.filter fun i ↦ P i = i) = {a, b} := by ext; simp [h]
  simp [NCPartialMatching.defectCount, he, hab.ne]

private theorem two_defects {N : ℕ} (P : NCPartialMatching N) (h : P.defectCount = 2) :
    ∃ a b, a < b ∧ ∀ i, P i = i ↔ i = a ∨ i = b := by
  obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp h
  have fix (i) : P i = i ↔ i = a ∨ i = b := by
    simpa using Finset.ext_iff.mp he i
  rcases lt_or_gt_of_ne hab with lt | gt
  · exact ⟨a, b, lt, fix⟩
  · exact ⟨b, a, gt, fun i ↦ (fix i).trans or_comm⟩

/-- In any overlay with two lower ends and a perfect upper page the ends lie together. -/
private theorem ends_join {N : ℕ} (P Q : NCPartialMatching N) (hp : ∀ i, P i ≠ i)
    {a b : Fin N} (hf : ∀ i, Q i = i ↔ i = a ∨ i = b) : OverlayPath P Q a b := by
  classical
  let c := OverlayPath P.toFun Q.toFun a
  let p (x : { i // c i }) : { i // c i } := ⟨P x.1, x.2.tail (.inl rfl)⟩
  let q (x : { i // c i }) : { i // c i } := ⟨Q x.1, x.2.tail (.inr rfl)⟩
  have even := card_mod_two_of_free_involution p (fun x ↦ Subtype.ext (P.involutive x.1))
    (fun x h ↦ hp x.1 (congrArg Subtype.val h))
  have cnt := card_mod_two_of_involution q (fun x ↦ Subtype.ext (Q.involutive x.1))
  by_contra h
  have one : Fintype.card { x // q x = x } = 1 := by
    apply Fintype.card_eq_one_iff.mpr
    refine ⟨⟨⟨a, .refl⟩, Subtype.ext ((hf _).mpr (.inl rfl))⟩, ?_⟩
    intro y
    apply Subtype.ext
    apply Subtype.ext
    exact ((hf _).mp (congrArg Subtype.val y.2)).resolve_right (fun e ↦ h (e ▸ y.1.2))
  unfold Nat.ModEq at cnt
  simp only [← Nat.card_eq_fintype_card] at cnt one even
  omega

private def cutFun {m : ℕ} (Q : NCMatching m) (p i : Fin (2 * m)) :=
  if i = p ∨ i = Q p then i else Q i

private theorem cut_fixed {m : ℕ} (Q : NCMatching m) (p i : Fin (2 * m)) :
    cutFun Q p i = i ↔ i = p ∨ i = Q p := by
  unfold cutFun
  split <;> simp_all [Q.no_fixed]

private def cutPage {m : ℕ} (Q : NCMatching m) (p : Fin (2 * m))
    (he : Q.isExteriorArch p (Q p)) : NCPartialMatching (2 * m) where
  toFun := cutFun Q p
  involutive := by
    intro i
    simp only [cutFun]
    split_ifs <;> grind [Q.involutive i, Q.involutive p, Q.involutive.injective.eq_iff]
  noncrossing := by
    intro a b c d ab bc cd ac bd
    simp only [cutFun] at ac bd
    split_ifs at ac bd <;> grind [Q.noncrossing]
  exposed_fixed := by
    intro a i ai ia hi
    have left : a < i := ai
    have right : i < Q a := by unfold cutFun at ia; split_ifs at ia <;> grind
    rcases (cut_fixed Q p i).mp hi with hi | hi <;> subst i
    · rcases lt_trichotomy (Q a) (Q p) with lt | eq | gt
      · exact Q.noncrossing _ _ _ _ left right lt rfl rfl
      · exact left.ne (Q.involutive.injective eq)
      · exact he.2.2 a left gt
    · rcases lt_trichotomy a p with lt | eq | gt
      · exact he.2.2 a lt right
      · exact right.ne (congrArg Q eq.symm)
      · exact Q.noncrossing _ _ _ _ gt left right rfl rfl

private theorem cut_connected {m : ℕ} (P Q : NCMatching m) (p : Fin (2 * m))
    (he : Q.isExteriorArch p (Q p)) :
    IsOverlayConnected (fullPage P) (cutPage Q p he) ↔ IsOverlayConnected P Q := by
  have join := ends_join (fullPage P) (cutPage Q p he) P.no_fixed (cut_fixed Q p)
  constructor
  · intro h x y
    induction h x y with
    | refl => exact .refl
    | @tail u v _ step ih =>
      rcases step with rfl | rfl
      · exact ih.tail (.inl rfl)
      · change OverlayPath P.toFun Q.toFun x (cutFun Q p u)
        unfold cutFun
        split <;> first | exact ih | exact ih.tail (.inr rfl)
  · intro h x y
    induction h x y with
    | refl => exact .refl
    | @tail u v _ step ih =>
      rcases step with rfl | rfl
      · exact ih.tail (.inl rfl)
      · by_cases hu : u = p ∨ u = Q p
        · rcases hu with rfl | rfl
          · exact ih.trans join
          · rw [Q.involutive]
            exact ih.trans (join.reverse (fullPage P).involutive (cutPage Q p he).involutive)
        · exact ih.tail (.inr (by change Q u = cutFun Q p u; simp [cutFun, hu]))

private def cutMarked {m : ℕ} (x : MarkedClosedMeander m) : OpenMeander (2 * m) :=
  let P := x.1.1.1.1
  let Q := x.1.1.1.2
  let p := x.1.2
  ⟨(fullPage P, cutPage Q p x.2), by simpa using no_defects P, by
    simpa using fixedSet (cutPage Q p x.2) x.2.1 (cut_fixed Q p),
    (cut_connected P Q p x.2).mpr x.1.1.2⟩

private def glueFun {N : ℕ} (Q : NCPartialMatching N) (a b i : Fin N) :=
  if i = a then b else if i = b then a else Q i

private def gluePage {m : ℕ} (Q : NCPartialMatching (2 * m)) {a b : Fin (2 * m)}
    (hab : a < b) (hf : ∀ i, Q i = i ↔ i = a ∨ i = b) : NCMatching m where
  toFun := glueFun Q a b
  involutive := by
    intro i
    have qa := (hf a).mpr (.inl rfl)
    have qb := (hf b).mpr (.inr rfl)
    unfold glueFun
    split_ifs <;> grind [Q.involutive i]
  no_fixed := by
    intro i
    simp only [glueFun]
    split_ifs <;> grind [hf i]
  noncrossing := by
    intro i j k l ij jk kl ik jl
    have qa := (hf a).mpr (.inl rfl)
    have qb := (hf b).mpr (.inr rfl)
    simp only [glueFun] at ik jl
    split_ifs at ik jl <;> grind [Q.noncrossing, Q.exposed_fixed]

private theorem glue_exterior {m : ℕ} (Q : NCPartialMatching (2 * m)) {a b : Fin (2 * m)}
    (hab : a < b) (hf : ∀ i, Q i = i ↔ i = a ∨ i = b) :
    (gluePage Q hab hf).isExteriorArch a ((gluePage Q hab hf) a) := by
  change a < glueFun Q a b a ∧ _ ∧ ∀ i, i < a → ¬ glueFun Q a b a < glueFun Q a b i
  simp only [glueFun, ↓reduceIte]
  refine ⟨hab, trivial, ?_⟩
  intro i hi
  simp only [hi.ne, (hi.trans hab).ne, ↓reduceIte]
  intro hb
  exact Q.exposed_fixed i a hi (hab.trans hb) ((hf a).mpr (.inl rfl))

private theorem cut_glue {m : ℕ} (Q : NCPartialMatching (2 * m)) {a b : Fin (2 * m)}
    (hab : a < b) (hf : ∀ i, Q i = i ↔ i = a ∨ i = b) :
    cutPage (gluePage Q hab hf) a (glue_exterior Q hab hf) = Q := by
  apply NCPartialMatching.ext
  funext i
  change (if i = a ∨ i = glueFun Q a b a then i else glueFun Q a b i) = Q i
  simp only [glueFun, ↓reduceIte]
  split_ifs <;> grind [hf i]

private theorem cutMarked_surjective (m : ℕ) : Function.Surjective (@cutMarked m) := by
  intro x
  obtain ⟨⟨U, L⟩, hu, hl, conn⟩ := x
  simp only [Nat.mul_mod_right, tsub_zero] at hu hl
  have free (i) : U i ≠ i := by
    intro hi
    have he := Finset.card_eq_zero.mp hu
    exact Finset.notMem_empty i (he ▸ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))
  let P : NCMatching m := ⟨U, U.involutive, free, U.noncrossing⟩
  obtain ⟨a, b, hab, hf⟩ := two_defects L hl
  let Q := gluePage L hab hf
  have extArch := glue_exterior L hab hf
  have eqL := cut_glue L hab hf
  have hc : IsOverlayConnected P Q := (cut_connected P Q a extArch).mp (by rwa [eqL])
  refine ⟨⟨(⟨(P, Q), hc⟩, a), extArch⟩, Subtype.ext (Prod.ext rfl eqL)⟩

private theorem cutMarked_injective (m : ℕ) : Function.Injective (@cutMarked m) := by
  rintro ⟨⟨⟨⟨P, Q⟩, c⟩, p⟩, e⟩ ⟨⟨⟨⟨P', Q'⟩, c'⟩, p'⟩, e'⟩ eqn
  have hP : P = P' := NCMatching.ext (congrArg (fun x : OpenMeander (2 * m) ↦ x.1.1.toFun) eqn)
  have same (i) : cutFun Q p i = cutFun Q' p' i :=
    congrArg (fun x : OpenMeander (2 * m) ↦ x.1.2 i) eqn
  have hf (i) : (i = p ∨ i = Q p) ↔ (i = p' ∨ i = Q' p') := by
    rw [← cut_fixed, same, cut_fixed]
  have lp := e.1
  have lp' := e'.1
  have hp : p = p' := by grind [hf p, hf p']
  subst p'
  have hq : Q p = Q' p := by grind [hf (Q p)]
  have hQ : Q = Q' := by
    apply NCMatching.ext
    funext i
    have hh := same i
    simp only [cutFun] at hh
    split_ifs at hh <;> grind [Q.involutive p, Q'.involutive p]
  subst P'
  subst Q'
  rfl

/-- Closing the two exposed ends marks an exterior lower arch. -/
noncomputable def openMeanderEvenEquivMarkedClosed (m : ℕ) (hm : 1 ≤ m) :
    OpenMeander (2 * m) ≃ MarkedClosedMeander m := by
  cases m with
  | zero => omega
  | succ m => exact (Equiv.ofBijective cutMarked
      ⟨cutMarked_injective (m + 1), cutMarked_surjective (m + 1)⟩).symm

/-- The even open count is the sum of exterior lower arches of closed pairs. -/
theorem openMeanderCount_even_eq_sum (m : ℕ) (hm : 1 ≤ m) :
    openMeanderCount (2 * m) = ∑ pq : ClosedMeander m, pq.1.2.exteriorArchCount := by
  let e : MarkedClosedMeander m ≃ (pq : ClosedMeander m) ×
      { p : Fin (2 * m) // pq.1.2.isExteriorArch p (pq.1.2 p) } :=
    ⟨fun x ↦ ⟨x.1.1, x.1.2, x.2⟩, fun x ↦ ⟨(x.1, x.2.1), x.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  simp only [openMeanderCount, show 2 * m ≠ 0 by omega, ↓reduceIte]
  rw [Fintype.card_congr
    ((openMeanderEvenEquivMarkedClosed m hm).trans e), Fintype.card_sigma]
  simp [NCMatching.exteriorArchCount, Fintype.card_subtype]

private abbrev ExposedOne (m : ℕ) := { Q : NCDefectMatching m //
  ∀ a, ¬ (a < Q.defect ∧ Q.defect < Q a) }

private def attachFun {m : ℕ} (Q : NCDefectMatching m) : Fin (2 * (m + 1)) → Fin (2 * (m + 1)) :=
  Fin.cases Q.defect.succ (fun i ↦ if i = Q.defect then 0 else (Q i).succ)

private theorem attach_zero {m : ℕ} (Q : NCDefectMatching m) : attachFun Q 0 = Q.defect.succ := rfl

private theorem attach_succ {m : ℕ} (Q : NCDefectMatching m) (i : Fin (2 * m + 1)) :
    attachFun Q i.succ = if i = Q.defect then 0 else (Q i).succ := rfl

private def attachPage {m : ℕ} (D : ExposedOne m) : NCMatching (m + 1) := by
  let Q := D.1
  have qx : Q Q.defect = Q.defect := (Q.fixed_iff _).mpr rfl
  have neq {i} (h : i ≠ Q.defect) : Q i ≠ Q.defect :=
    fun e ↦ h (Q.involutive.injective (e.trans qx.symm))
  refine ⟨attachFun Q, ?_, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [attach_zero, attach_succ]
    · by_cases h : j = Q.defect <;> simp [attach_succ, h, attach_zero, neq, Q.involutive j]
  · intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact Fin.succ_ne_zero _
    · by_cases h : j = Q.defect <;> simp [attach_succ, h, Q.fixed_iff, Ne.symm (Fin.succ_ne_zero _)]
  · intro a b c d hab hbc hcd hac hbd
    obtain ⟨b, rfl⟩ := Fin.exists_succ_eq_of_ne_zero (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hab))
    obtain ⟨c, rfl⟩ := Fin.exists_succ_eq_of_ne_zero (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hbc))
    obtain ⟨d, rfl⟩ := Fin.exists_succ_eq_of_ne_zero (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hcd))
    have eqSucc {i j : Fin (2 * m + 1)} (eqn : attachFun Q i.succ = j.succ) : Q i = j := by
      by_cases h : i = Q.defect
      · exact False.elim ((Fin.succ_ne_zero j) (by simpa [attach_succ, h] using eqn.symm))
      · simpa [attach_succ, h] using eqn
    have bd := eqSucc hbd
    rcases eq_or_ne a 0 with rfl | ha
    · have ac : Q.defect = c := Fin.succ_inj.mp hac
      exact D.2 b ⟨ac ▸ Fin.succ_lt_succ_iff.mp hbc, bd ▸ ac ▸ Fin.succ_lt_succ_iff.mp hcd⟩
    · obtain ⟨a, rfl⟩ := Fin.exists_succ_eq_of_ne_zero ha
      exact Q.noncrossing a b c d (Fin.succ_lt_succ_iff.mp hab) (Fin.succ_lt_succ_iff.mp hbc)
        (Fin.succ_lt_succ_iff.mp hcd) (eqSucc hac) bd

private def deletePage {m : ℕ} (P : NCMatching (m + 1)) : NCDefectMatching m := by
  let x := (P 0).pred (P.no_fixed 0)
  have px : P 0 = x.succ := (Fin.succ_pred _ _).symm
  have xp : P x.succ = 0 := px ▸ P.involutive 0
  have nz {i : Fin (2 * m + 1)} (h : i ≠ x) : P i.succ ≠ 0 :=
    fun e ↦ h (Fin.succ_inj.mp (P.involutive.injective (e.trans xp.symm)))
  let q (i : Fin (2 * m + 1)) := if h : i = x then i else (P i.succ).pred (nz h)
  have val {i} (h : i ≠ x) : (q i).succ = P i.succ := by simp [q, h]
  have ne {i} (h : i ≠ x) : q i ≠ x := fun e ↦ Fin.succ_ne_zero i
    (P.involutive.injective ((val h).symm.trans ((congrArg Fin.succ e).trans px.symm)))
  have pair {i j} (hij : i ≠ j) (e : q i = j) : P i.succ = j.succ := by
    have hx : i ≠ x := fun h ↦ hij (by simpa [q, h] using e)
    exact (val hx).symm.trans (congrArg Fin.succ e)
  refine ⟨q, x, ?_, ?_, ?_⟩
  · intro i
    by_cases h : i = x
    · simp [q, h]
    · apply Fin.succ_inj.mp
      rw [val (ne h), val h, P.involutive]
  · intro i
    by_cases h : i = x
    · simp [q, h]
    · exact ⟨fun e ↦ False.elim (P.no_fixed i.succ ((val h).symm.trans (congrArg Fin.succ e))),
        False.elim ∘ h⟩
  · intro a b c d hab hbc hcd hac hbd
    exact P.noncrossing _ _ _ _ (Fin.succ_lt_succ_iff.mpr hab) (Fin.succ_lt_succ_iff.mpr hbc)
      (Fin.succ_lt_succ_iff.mpr hcd) (pair (hab.trans hbc).ne hac) (pair (hbc.trans hcd).ne hbd)

private theorem attach_delete {m : ℕ} (P : NCMatching (m + 1)) :
    attachFun (deletePage P) = P.toFun := by
  funext i
  refine Fin.cases (Fin.succ_pred _ (P.no_fixed 0)) (fun j ↦ ?_) i
  rw [attach_succ]
  by_cases h : j = (deletePage P).defect
  · simp only [h, ↓reduceIte]
    change 0 = P ((P 0).pred (P.no_fixed 0)).succ
    rw [Fin.succ_pred, P.involutive]
  · simp only [h, ↓reduceIte]
    change (if h : j = (deletePage P).defect then j else (P j.succ).pred _).succ = _
    simp [h]

private def deleteOne {m : ℕ} (P : NCMatching (m + 1)) : ExposedOne m := by
  let Q := deletePage P
  refine ⟨Q, ?_⟩
  intro a ha
  change a < Q.defect ∧ Q.defect < Q a at ha
  have pz : P 0 = Q.defect.succ := congrFun (attach_delete P).symm 0
  have pa : P a.succ = (Q a).succ := (congrFun (attach_delete P).symm a.succ).trans (by
    change attachFun Q a.succ = _
    simp [attach_succ, ha.1.ne])
  exact P.noncrossing 0 a.succ _ _ (Fin.succ_pos _) (Fin.succ_lt_succ_iff.mpr ha.1)
    (Fin.succ_lt_succ_iff.mpr ha.2) pz pa

private theorem attach_injective {m : ℕ} : Function.Injective (@attachPage m) := by
  intro D E h
  have eqn := congrArg NCMatching.toFun h
  change attachFun D.1 = attachFun E.1 at eqn
  have hd := Fin.succ_inj.mp (congrFun eqn 0)
  apply Subtype.ext
  apply NCDefectMatching.ext _ hd
  funext i
  by_cases hi : i = D.1.defect
  · exact ((D.1.fixed_iff i).mpr hi).trans ((E.1.fixed_iff i).mpr (hi.trans hd)).symm
  · simpa [attach_succ, ← hd, hi] using congrFun eqn i.succ

private def attachEquiv (m : ℕ) : ExposedOne m ≃ NCMatching (m + 1) :=
  ⟨attachPage, deleteOne,
    fun D ↦ attach_injective (NCMatching.ext (attach_delete (attachPage D))),
    fun P ↦ NCMatching.ext (attach_delete P)⟩

private def asPartial {m : ℕ} (D : ExposedOne m) : NCPartialMatching (2 * m + 1) :=
  ⟨D.1, D.1.involutive, D.1.noncrossing, fun a i ha hi h ↦
    D.2 a ((D.1.fixed_iff i).mp h ▸ And.intro ha hi)⟩

private theorem asPartial_count {m : ℕ} (D : ExposedOne m) : (asPartial D).defectCount = 1 := by
  change (Finset.univ.filter fun i ↦ D.1 i = i).card = 1
  apply Finset.card_eq_one.mpr
  exact ⟨D.1.defect, by ext i; simp [D.1.fixed_iff]⟩

private noncomputable def uniqueDefect {m : ℕ} (Q : NCPartialMatching (2 * m + 1))
    (h : Q.defectCount = 1) : ExposedOne m := by
  classical
  let e := Finset.card_eq_one.mp h
  have hf (i) : Q i = i ↔ i = e.choose := by simpa using Finset.ext_iff.mp e.choose_spec i
  refine ⟨⟨Q, e.choose, Q.involutive, hf, Q.noncrossing⟩, ?_⟩
  exact fun a ⟨ha, hi⟩ ↦ Q.exposed_fixed a e.choose ha hi ((hf _).mpr rfl)

private theorem asPartial_inj {m : ℕ} : Function.Injective (@asPartial m) := by
  intro D E h
  have he (i) : D.1 i = E.1 i := congrArg (fun Q : NCPartialMatching _ ↦ Q i) h
  apply Subtype.ext
  apply NCDefectMatching.ext (funext he)
  exact (E.1.fixed_iff _).mp ((he _).symm.trans ((D.1.fixed_iff _).mpr rfl))

private theorem attach_pair_connected {m : ℕ} (D E : ExposedOne m) :
    IsOverlayConnected (attachPage D) (attachPage E) ↔ IsOverlayConnected D.1 E.1 := by
  let P := attachPage D
  let Q := attachPage E
  have he : Q.isExteriorArch 0 (Q 0) :=
    ⟨Fin.succ_pos _, rfl, fun a ha ↦ False.elim ((Fin.zero_le a).not_gt ha)⟩
  rw [← cut_connected P Q 0 he]
  let G := cutPage Q 0 he
  let π : Fin (2 * (m + 1)) → Fin (2 * m + 1) := Fin.cases D.1.defect id
  have pu (i) : P i.succ = if i = D.1.defect then 0 else (D.1 i).succ := rfl
  have gl (i) : G i.succ = (E.1 i).succ := by
    change (if i.succ = 0 ∨ i.succ = E.1.defect.succ then i.succ else attachFun E.1 i.succ) = _
    by_cases h : i = E.1.defect <;> simp [h, attach_succ, (E.1.fixed_iff _).mpr rfl]
  have gz : G 0 = 0 := by change cutFun Q 0 0 = 0; simp [cutFun]
  constructor
  · intro c x y
    suffices proj : ∀ i j, OverlayPath P.toFun G.toFun i j → OverlayPath D.1.toFun E.1.toFun
        (π i) (π j) from proj x.succ y.succ (c _ _)
    intro i j w
    induction w with
    | refl => exact .refl
    | @tail u v _ step ih =>
      rcases step with rfl | rfl
      · apply ih.tail
        left
        refine Fin.cases ((D.1.fixed_iff _).mpr rfl).symm (fun j ↦ ?_) u
        change π (P j.succ) = D.1 j
        rw [pu]
        split_ifs with h
        · exact h.symm.trans ((D.1.fixed_iff _).mpr h).symm
        · rfl
      · refine Fin.cases (motive := fun u ↦ OverlayPath D.1.toFun E.1.toFun (π i) (π u) →
            OverlayPath D.1.toFun E.1.toFun (π i) (π (G u))) (by simpa only [gz] using id)
            (fun j w ↦ w.tail (.inr (by rw [gl]; rfl))) u ih
  · intro c
    have lift (i j : Fin (2 * m + 1)) : OverlayPath P.toFun G.toFun i.succ j.succ := by
      induction c i j with
      | refl => exact .refl
      | @tail u v _ step ih =>
        rcases step with rfl | rfl
        · by_cases h : u = D.1.defect
          · simpa only [(D.1.fixed_iff u).mpr h] using ih
          · exact ih.tail (.inl (by simp [pu, h]))
        · exact ih.tail (.inr (gl _).symm)
    have toSite (i) : OverlayPath P.toFun G.toFun i (π i).succ :=
      Fin.cases (.single (.inl rfl)) (fun _ ↦ .refl) i
    intro i j
    exact ((toSite i).trans (lift _ _)).trans ((toSite j).reverse P.involutive G.involutive)

private noncomputable def oddPairs (m : ℕ) : OpenMeander (2 * m + 1) ≃
    { pq : ExposedOne m × ExposedOne m // IsOverlayConnected pq.1.1 pq.2.1 } where
  toFun x := ⟨(uniqueDefect x.1.1 (by simpa using x.2.1),
    uniqueDefect x.1.2 (by simpa using x.2.2.1)), x.2.2.2⟩
  invFun x := ⟨(asPartial x.1.1, asPartial x.1.2), by simpa using asPartial_count x.1.1,
    by simpa using asPartial_count x.1.2, x.2⟩
  left_inv _ := rfl
  right_inv _ := Subtype.ext (Prod.ext (asPartial_inj rfl) (asPartial_inj rfl))

/-- Adjoining one site joins the exposed end on each page to form a closed meander. -/
noncomputable def openMeanderOddEquivClosed (m : ℕ) (hm : 1 ≤ m) :
    OpenMeander (2 * m - 1) ≃ ClosedMeander m := by
  cases m with
  | zero => omega
  | succ k =>
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
    exact (oddPairs k).trans (((attachEquiv k).prodCongr (attachEquiv k)).subtypeEquiv
      fun x ↦ (attach_pair_connected x.1 x.2).symm)

/-- Odd open counts equal the corresponding closed counts. -/
theorem openMeanderCount_odd (m : ℕ) (hm : 1 ≤ m) :
    openMeanderCount (2 * m - 1) = closedMeanderCount m := by
  simpa only [openMeanderCount, closedMeanderCount, show 2 * m - 1 ≠ 0 by omega,
    show m ≠ 0 by omega, ↓reduceIte] using Fintype.card_congr (openMeanderOddEquivClosed m hm)

/-! ## Reversal and folding of marked paths -/

private def reversedMark {n : ℕ} (x : MarkedClosedMeander n) : MarkedClosedMeander n := by
  let Q := x.1.1.1.2
  let p := x.1.2
  let q := Q p
  have qp : Q q = p := Q.involutive p
  have pq : p < q := x.2.1
  refine ⟨(ClosedMeander.actReflEdge n x.1.1, q.rev), ?_⟩
  change q.rev < (Q q.rev.rev).rev ∧ _ ∧ ∀ a, a < q.rev → ¬ (Q q.rev.rev).rev < (Q a.rev).rev
  rw [Fin.rev_rev, qp]
  refine ⟨Fin.rev_lt_rev.mpr pq, rfl, ?_⟩
  intro a ha hb
  have qa : q < a.rev := Fin.rev_lt_rev.mp (by simpa using ha : a.rev.rev < q.rev)
  have ap := Fin.rev_lt_rev.mp hb
  exact x.2.2.2 (Q a.rev) ap (by change q < Q (Q a.rev); rwa [Q.involutive])

private theorem reversed_twice (n : ℕ) : Function.Involutive (@reversedMark n) := by
  intro x
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    apply Prod.ext <;> apply NCMatching.ext <;> funext i
    · change (x.1.1.1.1 i.rev.rev).rev.rev = _
      simp only [Fin.rev_rev]
    · change (x.1.1.1.2 i.rev.rev).rev.rev = _
      simp only [Fin.rev_rev]
  · change ((x.1.1.1.2 (x.1.1.1.2 x.1.2).rev.rev).rev).rev = _
    simp only [Fin.rev_rev]
    exact x.1.1.1.2.involutive _

namespace OpenFold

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

private theorem throughMark {n : ℕ} (Q : Page n) (a : Fin n) (ha : Q.partner a = a)
    (min_a : ∀ i, Q.partner i = i → a ≤ i) :
    (double Q).isExteriorArch (L a) (double Q (L a)) := by
  have cross : double Q (L a) = U a := (eqLU Q a a).mpr ⟨ha, rfl⟩
  refine ⟨cross ▸ lu a a, rfl, ?_⟩
  intro i hi h
  rw [cross] at h
  rcases sides i with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · change U a < partner Q (L j) at h
    rw [partnerL] at h
    split_ifs at h with hj
    · exact (not_lt_of_ge (min_a j hj)) ((ll _ _).mp hi)
    · exact (lu _ _).not_gt h
  · exact (lu _ _).not_gt hi

private theorem mark_through {n : ℕ} (Q : Page n) {p : Fin (2 * n)}
    (he : (double Q).isExteriorArch p (double Q p)) (hc : (double Q p).rev = p) :
    ∃ a, L a = p ∧ Q.partner a = a ∧ ∀ i, Q.partner i = i → a ≤ i := by
  have hp := he.1
  have cross : double Q p = p.rev := (Fin.rev_rev _).symm.trans (congrArg Fin.rev hc)
  rcases sides p with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · have ha := ((eqLU Q a a).mp cross).1
    refine ⟨a, rfl, ha, ?_⟩
    intro i hi
    by_contra! lt
    exact he.2.2 (L i) lt (by
      rw [cross]
      change U a < partner Q (L i)
      simp only [partnerL, hi, ↓reduceIte]
      exact (uu _ _).mpr lt)
  · rw [cross] at hp
    change U a < (L a).rev.rev at hp
    exact False.elim ((lu _ _).not_gt (Fin.rev_rev _ ▸ hp))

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

private abbrev FixedMark (n : ℕ) := { x : MarkedClosedMeander n // reversedMark x = x }

private def fixedUpper {n : ℕ} (x : FixedMark n) :=
  restrictPage x.1.1.1.1.1 (congrArg (fun z : MarkedClosedMeander n ↦ z.1.1.1.1) x.2)

private def fixedLower {n : ℕ} (x : FixedMark n) :=
  restrictPage x.1.1.1.1.2 (congrArg (fun z : MarkedClosedMeander n ↦ z.1.1.1.2) x.2)

private theorem recover_upper {n : ℕ} (x : FixedMark n) :
    double (fixedUpper x) = x.1.1.1.1.1 := double_restrict ..

private theorem recover_lower {n : ℕ} (x : FixedMark n) :
    double (fixedLower x) = x.1.1.1.1.2 := double_restrict ..

private theorem recover_mark {n : ℕ} (x : FixedMark n) :
    ∃ a, L a = x.1.1.2 ∧ (fixedLower x).partner a = a ∧
      ∀ i, (fixedLower x).partner i = i → a ≤ i := by
  apply mark_through <;> rw [recover_lower]
  · exact x.1.2
  · exact congrArg (fun z : MarkedClosedMeander n ↦ z.1.2) x.2

private def foldMark {n : ℕ} (hn : 0 < n) (x : FixedMark n) : OpenMeander n := by
  let P := fixedUpper x
  let Q := fixedLower x
  have base : IsOverlayConnected P.partner Q.partner := by
    obtain ⟨a, _, ha, _⟩ := recover_mark x
    apply (fold_connected P Q ha).mp
    exact recover_upper x ▸ recover_lower x ▸ x.1.1.1.2
  have cnt := fold_counts hn P Q (by obtain ⟨a, _, ha, _⟩ := recover_mark x; exact ⟨a, ha⟩) base
  exact ⟨(partialOf P, partialOf Q), cnt.1, cnt.2, base⟩

private theorem foldMark_injective {n : ℕ} (hn : 0 < n) : Function.Injective (foldMark hn) := by
  intro x y h
  have hu := ReflectionFold.Page.ext (congrArg (fun z : OpenMeander n ↦ z.1.1.toFun) h)
  change fixedUpper x = fixedUpper y at hu
  have hl := ReflectionFold.Page.ext (congrArg (fun z : OpenMeander n ↦ z.1.2.toFun) h)
  change fixedLower x = fixedLower y at hl
  obtain ⟨a, ax, ha, ma⟩ := recover_mark x
  obtain ⟨b, by', hb, mb⟩ := recover_mark y
  rw [hl] at ha ma
  have ab := le_antisymm (ma b hb) (mb a ha)
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · exact Subtype.ext (Prod.ext ((recover_upper x).symm.trans ((congrArg double hu).trans
      (recover_upper y))) ((recover_lower x).symm.trans ((congrArg double hl).trans
      (recover_lower y))))
  · exact ax.symm.trans ((congrArg L ab).trans by')

private theorem foldMark_surjective {n : ℕ} (hn : 0 < n) : Function.Surjective (foldMark hn) := by
  intro x
  let P := pageOf x.1.1
  let Q := pageOf x.1.2
  let s := Finset.univ.filter (fun i ↦ Q.partner i = i)
  have pos : 0 < s.card := by change 0 < x.1.2.defectCount; rw [x.2.2.1]; omega
  let a := s.min' (Finset.card_pos.mp pos)
  have ha : Q.partner a = a := (Finset.mem_filter.mp (s.min'_mem _)).2
  have min_a (i) (hi : Q.partner i = i) : a ≤ i :=
    s.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
  let z : MarkedClosedMeander n :=
    ⟨(⟨(double P, double Q), (fold_connected P Q ha).mpr x.2.2.2⟩, L a), throughMark Q a ha min_a⟩
  have hz : reversedMark z = z := by
    apply Subtype.ext
    apply Prod.ext
    · exact Subtype.ext (Prod.ext (double_refl P) (double_refl Q))
    · change (partner Q (L a)).rev = L a
      simp [partnerL, ha, U]
  refine ⟨⟨z, hz⟩, ?_⟩
  have hu : fixedUpper ⟨z, hz⟩ = P := restrict_double P
  have hl : fixedLower ⟨z, hz⟩ = Q := restrict_double Q
  exact Subtype.ext (Prod.ext (congrArg partialOf hu) (congrArg partialOf hl))

private theorem double_parity (n : ℕ) (hn : 1 ≤ n) :
    openMeanderCount (2 * n) ≡ openMeanderCount n [MOD 2] := by
  let e := Equiv.ofBijective (foldMark hn) ⟨foldMark_injective hn, foldMark_surjective hn⟩
  have h := card_mod_two_of_involution (@reversedMark n) (reversed_twice n)
  simpa only [openMeanderCount, show 2 * n ≠ 0 by omega, show n ≠ 0 by omega, ↓reduceIte,
    Fintype.card_congr (openMeanderEvenEquivMarkedClosed n hn), ← Fintype.card_congr e] using h

end OpenFold

private theorem powTwo_double (n : ℕ) : isPowTwo (2 * n) = isPowTwo n := by
  apply Bool.eq_iff_iff.mpr
  rw [isPowTwo_iff, isPowTwo_iff]
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero => simp at hk
    | succ k => exact ⟨k, by rw [pow_succ] at hk; omega⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k + 1, by rw [pow_succ, Nat.mul_comm]⟩

/-- An open meander count is odd precisely at a positive power of two. -/
theorem openMeanderCount_mod_two (N : ℕ) :
    openMeanderCount N % 2 = (isPowTwo N).toNat := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hz : N = 0
    · subst N; decide
    by_cases ho : N % 2 = 0
    · let k := N / 2
      have hk : 1 ≤ k := by dsimp [k]; omega
      have eqn : N = 2 * k := by dsimp [k]; omega
      rw [eqn, powTwo_double, ← ih k (by omega)]
      exact OpenFold.double_parity k hk
    · by_cases h1 : N = 1
      · subst N; rw [openMeanderCount_one]; decide
      let k := N / 2 + 1
      have hk : 2 ≤ k := by dsimp [k]; omega
      have eqn : N = 2 * k - 1 := by dsimp [k]; omega
      have hn : isPowTwo N = false := by
        apply Bool.eq_false_iff.mpr
        rintro h
        obtain ⟨j, hj⟩ := (isPowTwo_iff N).mp h
        cases j with
        | zero => exact h1 (by simpa using hj)
        | succ j => rw [pow_succ] at hj; omega
      rw [hn, eqn, openMeanderCount_odd _ (by omega)]
      simpa [closedMeanderCount, show k ≠ 0 by omega] using
        card_mod_two_of_free_involution (pageSwap k) (fun _ ↦ rfl) (pageSwap_no_fixed hk)

/-! ## Cuts between consecutive exterior pieces -/

private def Returns {n : ℕ} (P : Fin n → Fin n) (t : ℕ) : Prop :=
  ∀ i, i.val < t ↔ (P i).val < t

private instance {n : ℕ} (P : Fin n → Fin n) (t : ℕ) : Decidable (Returns P t) := by
  unfold Returns
  infer_instance

private theorem returns_iff {n : ℕ} (P : NCPartialMatching n) (t : ℕ) :
    Returns P.toFun t ↔ ∀ i, i.val < t → (P i).val < t :=
  ⟨fun h i ↦ (h i).mp, fun h i ↦ ⟨h i, fun hi ↦ P.involutive i ▸ h (P i) hi⟩⟩

private theorem return_end {n : ℕ} (P : NCPartialMatching n) (j : Fin n) :
    Returns P.toFun (j.val + 1) ↔ P j = j ∨ P.isExteriorArch (P j) j := by
  rw [returns_iff]
  change (∀ i, i.val < j.val + 1 → (P i).val < j.val + 1) ↔
    P j = j ∨ P j < j ∧ P (P j) = j ∧ ∀ a, a < P j → ¬ j < P a
  simp only [Nat.lt_succ_iff, ← Fin.le_def]
  constructor
  · intro h
    rcases (h j le_rfl).eq_or_lt with eq | lt
    · exact .inl eq
    · exact .inr ⟨lt, P.involutive j, fun a ha ↦ (h a (ha.trans lt).le).not_gt⟩
  · rintro (fix | ⟨lt, _, ext⟩) a ha
    · by_contra! h
      exact P.exposed_fixed a j (lt_of_le_of_ne ha (fun e ↦ h.ne' (e ▸ fix))) h fix
    · by_contra! h
      rcases lt_trichotomy a (P j) with l | e | g
      · exact ext a l h
      · exact h.ne' (e ▸ P.involutive j)
      · rcases ha.eq_or_lt with eq | l
        · exact h.not_ge (eq ▸ lt.le)
        · exact P.noncrossing _ _ _ _ g l h (P.involutive j) rfl

private theorem return_even {m : ℕ} (P : NCMatching m) {t : ℕ} (ht : t ≤ 2 * m)
    (h : Returns P.toFun t) : t % 2 = 0 := by
  let inc (i : Fin t) := i.castLE ht
  let f (i : Fin t) : Fin t := ⟨(P (inc i)).val, (h _).mp i.isLt⟩
  have hi (i) : inc (f i) = P (inc i) := rfl
  simpa only [Fintype.card_fin] using card_mod_two_of_free_involution f
    (fun i ↦ Fin.ext (by change (P (inc (f i))).val = _; rw [hi, P.involutive]; rfl))
    (fun i h ↦ P.no_fixed (inc i) (congrArg inc h))

private def LinearCut (m : ℕ) := { z : ClosedMeander m × Fin (m + 1) //
  0 < z.2.val ∧ Returns z.1.1.2 (2 * z.2.val) }
  deriving Fintype, DecidableEq

private def linearCutEquiv (m : ℕ) : MarkedClosedMeander m ≃ LinearCut m where
  toFun x := by
    let Q := x.1.1.1.2
    let p := x.1.2
    let j := Q p
    have ret := (return_end (fullPage Q) j).mpr (.inr (by
      change Q.isExteriorArch (Q (Q p)) (Q p)
      rw [Q.involutive]
      exact x.2))
    have par := return_even Q (Nat.succ_le_of_lt j.isLt) ret
    have hj := j.isLt
    exact ⟨(x.1.1, ⟨(j.val + 1) / 2, by omega⟩), by dsimp; omega,
      (show 2 * ((j.val + 1) / 2) = j.val + 1 by omega).symm ▸ ret⟩
  invFun x := by
    let Q := x.1.1.1.2
    let t := x.1.2.val
    have ht : t ≤ m := Nat.le_of_lt_succ x.1.2.isLt
    have pos : 0 < t := x.2.1
    let j : Fin (2 * m) := ⟨2 * t - 1, by omega⟩
    have hj : j.val + 1 = 2 * t := by dsimp [j]; omega
    have hret := (return_end (fullPage Q) j).mp (hj.symm ▸ x.2.2)
    have he := hret.resolve_left (Q.no_fixed j)
    refine ⟨(x.1.1, Q j), ?_⟩
    change Q.isExteriorArch (Q j) (Q (Q j))
    rwa [Q.involutive]
  left_inv x := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    let Q := x.1.1.1.2
    let p := x.1.2
    suffices he : (⟨2 * (((Q p).val + 1) / 2) - 1, _⟩ : Fin (2 * m)) = Q p by
      exact (congrArg Q he).trans (Q.involutive p)
    have ret := (return_end (fullPage Q) (Q p)).mpr (.inr (by
      change Q.isExteriorArch (Q (Q p)) (Q p); rw [Q.involutive]; exact x.2))
    have par := return_even Q (Nat.succ_le_of_lt (Q p).isLt) ret
    apply Fin.ext
    dsimp
    omega
  right_inv x := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    apply Fin.ext
    let Q := x.1.1.1.2
    let j : Fin (2 * m) := ⟨2 * x.1.2.val - 1, by have := x.1.2.isLt; have := x.2.1; omega⟩
    change ((Q (Q j)).val + 1) / 2 = _
    rw [Q.involutive]
    dsimp [j]
    have := x.2.1
    omega

namespace OpenFold

private abbrev Preserves {α : Type*} (p : α → Prop) (f : α → α) := ∀ x, p x ↔ p (f x)

private def Band {n : ℕ} (k : ℕ) (x : Fin (2 * n)) : Prop := (foldSite x).val < k

private instance {n : ℕ} (k : ℕ) (x : Fin (2 * n)) : Decidable (Band k x) :=
  inferInstanceAs (Decidable (_ < _))

private theorem band_rotate {n k : ℕ} (hk : k ≤ n) (x : Fin (2 * n)) :
    Band k x ↔ (rotPerm n k x).val < 2 * k := by
  rw [rotPerm_val]
  rcases sides x with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simp only [Band, foldL]
    change i.val < k ↔ (i.val + k) % (2 * n) < 2 * k
    rw [Nat.mod_eq_of_lt (by have := i.isLt; omega)]
    omega
  · simp only [Band, foldU]
    change i.val < k ↔ (2 * n - (i.val + 1) + k) % (2 * n) < 2 * k
    have := i.isLt
    by_cases h : i.val < k
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega

private theorem rotate_preserves (n k : ℕ) (hk : k ≤ n) (x : ClosedMeander n) :
    Preserves (Band k) x.1.2 ↔ Returns ((ClosedMeander.actRot n k x).1.2) (2 * k) := by
  let r := rotPerm n k
  have act (i) : (ClosedMeander.actRot n k x).1.2 (r i) = r (x.1.2 i) := by
    change actRot n k x.1.2 (r i) = _
    simp only [actRot_apply, r, Equiv.symm_apply_apply]
  constructor
  · intro h i
    obtain ⟨i, rfl⟩ := r.surjective i
    rw [act]
    exact (band_rotate hk i).symm.trans ((h i).trans (band_rotate hk _))
  · intro h i
    have e := h (r i)
    rw [act] at e
    exact (band_rotate hk i).trans (e.trans (band_rotate hk _).symm)

private def Proper (n : ℕ) := { z : ClosedMeander n × Fin n //
  0 < z.2.val ∧ Preserves (Band z.2.val) z.1.1.2 }
  deriving Fintype, DecidableEq

private def properEquiv (n : ℕ) (hn : 0 < n) :
    LinearCut n ≃ ClosedMeander n ⊕ Proper n where
  toFun x := if h : x.1.2.val = n then .inl x.1.1 else
    let k : Fin n := ⟨x.1.2.val, by have := x.1.2.isLt; omega⟩
    let r := ClosedMeander.actRot n k.val
    .inr ⟨(r.symm x.1.1, k), x.2.1, (rotate_preserves n k k.isLt.le _).mpr (by
      change Returns (r (r.symm x.1.1)).1.2 _
      simpa only [Equiv.apply_symm_apply] using x.2.2)⟩
  invFun
    | .inl x => ⟨(x, Fin.last n), hn, fun i ↦ iff_of_true i.isLt (x.1.2 i).isLt⟩
    | .inr z => ⟨(ClosedMeander.actRot n z.1.2.val z.1.1, z.1.2.castSucc), z.2.1,
        (rotate_preserves n _ z.1.2.isLt.le _).mp z.2.2⟩
  left_inv x := by
    dsimp only
    split_ifs with h
    · exact Subtype.ext (Prod.ext rfl (Fin.ext h.symm))
    · exact Subtype.ext (Prod.ext (Equiv.apply_symm_apply ..) rfl)
  right_inv := by
    rintro (x | z)
    · simp only [Fin.val_last, ↓reduceDIte]
    · simp only [Fin.val_castSucc, z.1.2.isLt.ne, ↓reduceDIte, Equiv.symm_apply_apply]
      rfl

private theorem proper_count (n : ℕ) (hn : 0 < n) :
    openMeanderCount (2 * n) = closedMeanderCount n + Fintype.card (Proper n) := by
  let e := ((openMeanderEvenEquivMarkedClosed n hn).trans (linearCutEquiv n)).trans
    (properEquiv n hn)
  simpa [openMeanderCount, closedMeanderCount, hn.ne', Fintype.card_sum] using Fintype.card_congr e

private theorem band_rev {n : ℕ} (k : ℕ) (i : Fin (2 * n)) : Band k i.rev ↔ Band k i := by
  rcases sides i with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · change (foldSite (U j)).val < k ↔ _
    simp only [Band, foldL, foldU]
  · change (foldSite (L j).rev.rev).val < k ↔ _
    simp only [Band, Fin.rev_rev, foldL, foldU]

private theorem band_half {n k : ℕ} (hk : k ≤ n) (i : Fin (2 * n)) :
    Band (n - k) (halfTurnPerm n i) ↔ ¬ Band k i := by
  have hl (j : Fin n) : halfTurnPerm n (L j) = U j.rev := by
    apply Fin.ext
    rw [halfTurnPerm_val]
    change (if j.val < n then j.val + n else j.val - n) = 2 * n - (n - (j.val + 1) + 1)
    simp only [j.isLt, ↓reduceIte]
    have := j.isLt
    omega
  have hu (j : Fin n) : halfTurnPerm n (U j) = L j.rev := by
    have eqn := congrArg (halfTurnPerm n) (hl j.rev)
    simpa only [halfTurnPerm_involutive n _, Fin.rev_rev] using eqn.symm
  rcases sides i with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
    simp only [Band, hl, hu, foldL, foldU, Fin.rev] <;> have := j.isLt <;> omega

private def v {n : ℕ} (x : Proper n) : Proper n :=
  ⟨(ClosedMeander.actReflEdge n x.1.1, x.1.2), x.2.1, fun i ↦ by
    change Band _ i ↔ Band _ (x.1.1.1.2 i.rev).rev
    rw [band_rev]
    exact (band_rev _ i).symm.trans (x.2.2 i.rev)⟩

private def u {n : ℕ} (x : Proper n) : Proper n := by
  let k := x.1.2
  have pos := x.2.1
  refine ⟨(ClosedMeander.actHalfTurn n x.1.1, ⟨n - k.val, by dsimp [k]; omega⟩),
    Nat.sub_pos_of_lt k.isLt, ?_⟩
  intro i
  obtain ⟨i, rfl⟩ := (halfTurnPerm n).surjective i
  change Band (n - k.val) _ ↔ Band (n - k.val) (actHalfTurn n x.1.1.1.2 (halfTurnPerm n i))
  rw [actHalfTurn_apply, halfTurnPerm_involutive n i, band_half k.isLt.le, band_half k.isLt.le]
  exact not_congr (x.2.2 i)

private theorem exchange_twice (n : ℕ) : Function.Involutive (@u n) := by
  intro x
  apply Subtype.ext
  apply Prod.ext
  · exact Subtype.ext (Prod.ext (actHalfTurn_involutive ..) (actHalfTurn_involutive ..))
  · apply Fin.ext
    change n - (n - x.1.2.val) = _
    have := x.1.2.isLt
    omega

private theorem reversal_twice (n : ℕ) : Function.Involutive (@v n) := by
  intro x
  apply Subtype.ext
  refine Prod.ext ?_ rfl
  apply Subtype.ext
  apply Prod.ext <;> apply NCMatching.ext <;> funext i
  · change (x.1.1.1.1 i.rev.rev).rev.rev = _
    simp only [Fin.rev_rev]
  · change (x.1.1.1.2 i.rev.rev).rev.rev = _
    simp only [Fin.rev_rev]

/-! ## Fixed cuts under block reversal -/

private def Half (n : ℕ) := { pq : NCPartialMatching n × NCPartialMatching n //
  IsOverlayConnected pq.1 pq.2 ∧ ((∃ i, pq.1 i = i) ∨ ∃ i, pq.2 i = i) }
  deriving Fintype, DecidableEq

private def HalfCut (n : ℕ) := { z : Half n × Fin n //
  0 < z.2.val ∧ Returns z.1.1.2 z.2.val }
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

private theorem double_band {n : ℕ} (k : ℕ) (Q : Page n) :
    Preserves (Band k) (double Q) ↔ Returns Q.partner k := by
  constructor
  · intro h i
    simpa only [Band, fold_proj, foldL] using h (L i)
  · intro h x
    simpa only [Band, fold_proj] using h (foldSite x)

private def vEquiv (n : ℕ) (hn : 0 < n) : { x : Proper n // v x = x } ≃ HalfCut n where
  toFun x := by
    let y := x.1.1.1
    let p := restrictPage y.1.1 (congrArg (fun z : Proper n ↦ z.1.1.1.1) x.2)
    let q := restrictPage y.1.2 (congrArg (fun z : Proper n ↦ z.1.1.1.2) x.2)
    have ep : double p = y.1.1 := double_restrict ..
    have eq : double q = y.1.2 := double_restrict ..
    have hc := (double_conn hn p q).mp (ep ▸ eq ▸ y.2)
    exact ⟨(⟨(partialOf p, partialOf q), hc⟩, x.1.1.2), x.1.2.1,
      (double_band _ q).mp (eq ▸ x.1.2.2)⟩
  invFun x := by
    let p := pageOf x.1.1.1.1
    let q := pageOf x.1.1.1.2
    let y : ClosedMeander n := ⟨(double p, double q), (double_conn hn p q).mpr x.1.1.2⟩
    refine ⟨⟨(y, x.1.2), x.2.1, (double_band _ q).mpr x.2.2⟩, ?_⟩
    exact Subtype.ext (Prod.ext (Subtype.ext (Prod.ext (double_refl p) (double_refl q))) rfl)
  left_inv x := Subtype.ext (Subtype.ext (Prod.ext (Subtype.ext (Prod.ext
    (double_restrict _ (congrArg (fun z : Proper n ↦ z.1.1.1.1) x.2))
    (double_restrict _ (congrArg (fun z : Proper n ↦ z.1.1.1.2) x.2)))) rfl))
  right_inv x := Subtype.ext (Prod.ext (Subtype.ext (Prod.ext (congrArg partialOf
    (restrict_double (pageOf x.1.1.1.1)))
    (congrArg partialOf (restrict_double (pageOf x.1.1.1.2)))))
    rfl)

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

private theorem attach_return {m : ℕ} (D : ExposedOne m) (k : ℕ) (hk : k ≤ 2 * m + 1)
    (ho : k % 2 = 1) : Returns (attachPage D) (k + 1) ↔ Returns D.1 k := by
  let Q := D.1
  have at_succ (i) : attachPage D (Fin.succ i) = if i = Q.defect then 0 else (Q i).succ := rfl
  constructor
  · intro h i
    by_cases e : i = Q.defect
    · rw [(Q.fixed_iff i).mpr e]
    · have eqn := h i.succ
      simpa only [at_succ, e, ↓reduceIte, Fin.val_succ, Nat.add_lt_add_iff_right] using eqn
  · intro h
    have deflt : Q.defect.val < k := by
      by_contra! ge
      let inc (i : Fin k) := i.castLE hk
      let f (i : Fin k) : Fin k := ⟨(Q (inc i)).val, (h _).mp i.isLt⟩
      have hi (i) : inc (f i) = Q (inc i) := rfl
      have even := card_mod_two_of_free_involution f
        (fun i ↦ Fin.ext (by change (Q (inc (f i))).val = _; rw [hi, Q.involutive]; rfl))
        (fun i e ↦ (not_lt_of_ge ge) (((Q.fixed_iff _).mp (congrArg inc e)) ▸ i.isLt))
      simp only [Fintype.card_fin] at even
      omega
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · change 0 < k + 1 ↔ Q.defect.val + 1 < k + 1
      omega
    · rw [at_succ]
      by_cases hj : j = Q.defect
      · subst j; simpa using deflt
      · simp only [hj, ↓reduceIte, Fin.val_succ, Nat.add_lt_add_iff_right]
        exact h j

private noncomputable def closeHalf (t : ℕ) : Half (2 * t + 1) ≃ ClosedMeander (t + 1) :=
  ((oddHalfEquiv _ (by omega)).trans (oddPairs t)).trans
    (((attachEquiv t).prodCongr (attachEquiv t)).subtypeEquiv
      fun x ↦ (attach_pair_connected x.1 x.2).symm)

private theorem closeHalf_return {t : ℕ} (x : Half (2 * t + 1)) (k : ℕ) (hk : k ≤ 2 * t + 1)
    (ho : k % 2 = 1) : Returns ((closeHalf t x).1.2) (k + 1) ↔ Returns x.1.2 k :=
  attach_return (uniqueDefect x.1.2 (half_odd_counts (by omega) x).2) k hk ho

private abbrev Earlier (b : ℕ) := { z : LinearCut b // z.1.2.val < b }

private def earlierEquiv (b : ℕ) : Earlier b ≃ Proper b where
  toFun x := by
    let k : Fin b := ⟨x.1.1.2.val, x.2⟩
    let r := ClosedMeander.actRot b k.val
    refine ⟨(r.symm x.1.1.1, k), x.1.2.1, (rotate_preserves b k k.isLt.le _).mpr ?_⟩
    change Returns (r (r.symm x.1.1.1)).1.2 _
    simpa only [Equiv.apply_symm_apply] using x.1.2.2
  invFun z := ⟨⟨(ClosedMeander.actRot b z.1.2.val z.1.1, z.1.2.castSucc), z.2.1,
    (rotate_preserves b _ z.1.2.isLt.le _).mp z.2.2⟩, z.1.2.isLt⟩
  left_inv _ := Subtype.ext (Subtype.ext (Prod.ext (Equiv.apply_symm_apply ..) rfl))
  right_inv _ := Subtype.ext (Prod.ext (Equiv.symm_apply_apply ..) rfl)

private abbrev OddHalfCut (n : ℕ) := { z : HalfCut n // z.1.2.val % 2 = 1 }

private noncomputable def oddEarlier (t : ℕ) : OddHalfCut (2 * t + 1) ≃ Earlier (t + 1) where
  toFun z := by
    let k := z.1.1.2.val
    have hk : k < 2 * t + 1 := z.1.1.2.isLt
    have ho : k % 2 = 1 := z.2
    have hr := (closeHalf_return z.1.1.1 k hk.le ho).mpr z.1.2.2
    have e : 2 * ((k + 1) / 2) = k + 1 := by omega
    exact ⟨⟨(closeHalf t z.1.1.1, ⟨(k + 1) / 2, by omega⟩), by dsimp; omega, e.symm ▸ hr⟩,
      by dsimp; omega⟩
  invFun z := by
    let l := z.1.1.2.val
    have hl : l < t + 1 := z.2
    have pos : 0 < l := z.1.2.1
    let k : Fin (2 * t + 1) := ⟨2 * l - 1, by omega⟩
    have hk : k.val + 1 = 2 * l := by dsimp [k]; omega
    have ho : k.val % 2 = 1 := by omega
    let x := (closeHalf t).symm z.1.1.1
    refine ⟨⟨(x, k), by change 0 < k.val; omega, (closeHalf_return x k k.isLt.le ho).mp ?_⟩, ho⟩
    simpa only [x, Equiv.apply_symm_apply, hk] using z.1.2.2
  left_inv z := by
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext (Equiv.symm_apply_apply ..) (Fin.ext ?_)
    change 2 * ((z.1.1.2.val + 1) / 2) - 1 = _
    have := z.2
    omega
  right_inv z := by
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext (Equiv.apply_symm_apply ..) (Fin.ext ?_)
    change (2 * z.1.1.2.val - 1 + 1) / 2 = _
    have := z.1.2.1
    omega

private abbrev OddCut (n : ℕ) := { x : Proper n // x.1.2.val % 2 = 1 }

private theorem proper_twice (n : ℕ) (hn : n % 2 = 1) :
    Fintype.card (Proper n) = 2 * Fintype.card (OddCut n) := by
  let e : { x : Proper n // ¬ x.1.2.val % 2 = 1 } ≃ OddCut n :=
    ⟨fun x ↦ ⟨u x.1, by
        change (n - x.1.1.2.val) % 2 = 1
        have := x.2
        have := x.1.1.2.isLt
        omega⟩,
      fun x ↦ ⟨u x.1, by change ¬ (n - x.1.1.2.val) % 2 = 1; have := x.2
                         have := x.1.1.2.isLt; omega⟩,
      fun x ↦ Subtype.ext (exchange_twice _ x.1), fun x ↦ Subtype.ext (exchange_twice _ x.1)⟩
  have hc := Fintype.card_congr (Equiv.sumCompl (fun x : Proper n ↦ x.1.2.val % 2 = 1))
  simpa only [Fintype.card_sum, Fintype.card_congr e, two_mul] using hc.symm

private theorem odd_fixed (n : ℕ) (hn : 0 < n) :
    Fintype.card (OddCut n) ≡ Fintype.card (OddHalfCut n) [MOD 2] := by
  let f (x : OddCut n) : OddCut n := ⟨v x.1, x.2⟩
  let e : { x // f x = x } ≃ { x : { y : Proper n // v y = y } // x.1.1.2.val % 2 = 1 } :=
    ⟨fun x ↦ ⟨⟨x.1.1, congrArg Subtype.val x.2⟩, x.1.2⟩,
      fun x ↦ ⟨⟨x.1.1, x.2⟩, Subtype.ext x.1.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let e' : { x : { y : Proper n // v y = y } // x.1.1.2.val % 2 = 1 } ≃ OddHalfCut n :=
    (vEquiv n hn).subtypeEquiv (fun _ ↦ Iff.rfl)
  rw [← Fintype.card_congr (e.trans e')]
  exact card_mod_two_of_involution f (fun x ↦ Subtype.ext (reversal_twice _ x.1))

end OpenFold

/-- The exterior-arch reduction at odd half-order. -/
theorem openMeanderCount_two_mul_odd_mod_four (m : ℕ) (hm : m % 2 = 1) :
    openMeanderCount (2 * m) ≡ closedMeanderCount m +
      2 * (if m = 1 then 0 else (isPowTwo (m + 1)).toNat) [MOD 4] := by
  by_cases h1 : m = 1
  · subst m; decide +kernel
  let t := m / 2
  have eqn : m = 2 * t + 1 := by dsimp [t]; omega
  have h := OpenFold.proper_count m (by omega)
  rw [OpenFold.proper_twice m hm] at h
  have par := OpenFold.odd_fixed m (by omega)
  have small := OpenFold.proper_count (t + 1) (by omega)
  have card := Fintype.card_congr ((OpenFold.oddEarlier t).trans (OpenFold.earlierEquiv (t + 1)))
  have ep := openMeanderCount_mod_two (2 * (t + 1))
  have even := card_mod_two_of_free_involution (pageSwap (t + 1)) (fun _ ↦ rfl)
    (pageSwap_no_fixed (by omega))
  change Fintype.card (ClosedMeander (t + 1)) % 2 = 0 at even
  simp only [closedMeanderCount, Nat.add_one_ne_zero, ↓reduceIte] at small
  rw [show 2 * (t + 1) = m + 1 by omega] at ep small
  unfold Nat.ModEq at par ⊢
  simp only [h1, ↓reduceIte]
  rw [← eqn] at card
  omega

namespace OpenFold

private abbrev Interior {n : ℕ} (P : NCPartialMatching n) :=
  { k : Fin n // 0 < k.val ∧ Returns P k.val }

private theorem interior_card {n : ℕ} (hn : 0 < n) (P : NCPartialMatching n) :
    Fintype.card (Interior P) + 1 = P.exteriorArchCount + P.defectCount := by
  let E := { p : Fin n // P.isExteriorArch p (P p) }
  let D := { i : Fin n // P i = i }
  let R := { j : Fin n // Returns P (j.val + 1) }
  let e : R ≃ E ⊕ D :=
    { toFun := fun j ↦ if h : P j.1 = j.1 then .inr ⟨j.1, h⟩ else
        .inl ⟨P j.1, by
          rw [P.involutive]
          exact ((return_end P _).mp j.2).resolve_left h⟩
      invFun := fun z ↦ z.elim
        (fun p ↦ ⟨P p.1, (return_end P _).mpr (.inr (by rw [P.involutive]; exact p.2))⟩)
        (fun i ↦ ⟨i.1, (return_end P _).mpr (.inl i.2)⟩)
      left_inv := fun j ↦ by
        dsimp only
        split_ifs <;> first | rfl | exact Subtype.ext (P.involutive _)
      right_inv := by
        rintro (p | i)
        · dsimp only
          have h := p.2.1.ne
          simp only [Sum.elim_inl, P.involutive _, h, ↓reduceDIte]
          rfl
        · simp only [Sum.elim_inr, i.2, ↓reduceDIte]
          rfl }
  let t : Fin n := ⟨n - 1, by omega⟩
  let f : R ≃ Option (Interior P) :=
    { toFun := fun j ↦ if h : j.1.val + 1 < n then some ⟨⟨j.1.val + 1, h⟩, by dsimp; omega, j.2⟩
        else none
      invFun
        | none => ⟨t, by
            change Returns P.toFun (n - 1 + 1)
            rw [show n - 1 + 1 = n by omega]
            exact fun i ↦ iff_of_true i.isLt (P i).isLt⟩
        | some k => ⟨⟨k.1.val - 1, by have := k.1.isLt; omega⟩,
            (show k.1.val - 1 + 1 = k.1.val by have := k.2.1; omega).symm ▸ k.2.2⟩
      left_inv := fun j ↦ by
        dsimp only
        split_ifs with h
        · exact Subtype.ext (Fin.ext (by simp))
        · exact Subtype.ext (Fin.ext (by change n - 1 = j.1.val; have := j.1.isLt; omega))
      right_inv := by
        rintro (_ | k)
        · simp [t, show n - 1 + 1 = n by omega]
        · simp only [show k.1.val - 1 + 1 = k.1.val by have := k.2.1; omega, k.1.isLt,
            ↓reduceDIte] }
  simpa [Fintype.card_option, Fintype.card_sum, E, D, Fintype.card_subtype,
    NCPartialMatching.exteriorArchCount, NCPartialMatching.defectCount] using
      Fintype.card_congr (f.symm.trans e)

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

private theorem v_card (h : ℕ) (hh : 0 < h) :
    Fintype.card { x : Proper (2 * h) // v x = x } = openExteriorWeight h := by
  classical
  let e : HalfCut (2 * h) ≃ (x : Half (2 * h)) × Interior x.1.2 :=
    ⟨fun x ↦ ⟨x.1.1, x.1.2, x.2⟩, fun x ↦ ⟨(x.1, x.2.1), x.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_congr ((vEquiv _ (by omega)).trans e), Fintype.card_sigma,
    ← Equiv.sum_comp (evenHalfEquiv h hh).symm, Fintype.sum_sum_type]
  change (∑ x : OpenMeander (2 * h), Fintype.card (Interior x.1.2)) +
    (∑ x : OpenMeander (2 * h), Fintype.card (Interior x.1.1)) = _
  simp only [openExteriorWeight, hh.ne', ↓reduceIte, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  have ha := interior_card (by omega : 0 < 2 * h) x.1.1
  have hb := interior_card (by omega : 0 < 2 * h) x.1.2
  have hu : x.1.1.defectCount = 0 := by simpa using x.2.1
  have hl : x.1.2.defectCount = 2 := by simpa using x.2.2.1
  omega

/-! ## The equal-block fixed sets -/

private theorem half_rev {n : ℕ} (i : Fin (2 * n)) :
    halfTurnPerm n i.rev = (halfTurnPerm n i).rev := by
  apply Fin.ext
  simp only [Fin.rev, halfTurnPerm_val]
  have := i.isLt
  split_ifs <;> omega

private theorem commute_uv (n : ℕ) : Function.Commute (@u n) (@v n) := by
  have pages (P : NCMatching n) :
      actHalfTurn n (actReflEdge n P) = actReflEdge n (actHalfTurn n P) := by
    apply NCMatching.ext
    funext i
    change actHalfTurn n (actReflEdge n P) i = (actHalfTurn n P i.rev).rev
    rw [actHalfTurn_apply, actHalfTurn_apply]
    change halfTurnPerm n (P (halfTurnPerm n i).rev).rev = _
    rw [half_rev, half_rev]
  intro x
  exact Subtype.ext (Prod.ext (Subtype.ext (Prod.ext (pages _) (pages _))) rfl)

private theorem rot_page_site {n : ℕ} (k : ℕ) (P : NCMatching n) (i : Fin (2 * n)) :
    actRot n k P (rotPerm n k i) = rotPerm n k (P i) := by simp [actRot_apply]

private theorem quarter_site {h : ℕ} (i : Fin (2 * (2 * h))) :
    rotPerm (2 * h) h (halfTurnPerm (2 * h) i.rev) = (rotPerm (2 * h) h i).rev := by
  have wrap (x : Fin (2 * (2 * h))) : (rotPerm (2 * h) h x).val =
      if x.val + h < 4 * h then x.val + h else x.val + h - 4 * h := by
    rw [rotPerm_val]
    conv_lhs => arg 2; rw [show 2 * (2 * h) = 4 * h by omega]
    split_ifs with hh
    · exact Nat.mod_eq_of_lt hh
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by have := x.isLt; omega)]
  apply Fin.ext
  simp only [Fin.rev, wrap, halfTurnPerm_val]
  have := i.isLt
  split_ifs <;> omega

private theorem quarter_pages (h : ℕ) (P : NCMatching (2 * h)) :
    actRot _ h (actHalfTurn _ (actReflEdge _ P)) = actReflEdge _ (actRot _ h P) := by
  apply NCMatching.ext
  funext j
  obtain ⟨i, rfl⟩ := (rotPerm (2 * h) h).surjective j
  rw [rot_page_site, actHalfTurn_apply]
  change rotPerm _ h (halfTurnPerm _ (P (halfTurnPerm _ i).rev).rev) =
    (actRot _ h P (rotPerm _ h i).rev).rev
  rw [← quarter_site i, rot_page_site, quarter_site, half_rev]

private def Seam (h : ℕ) (A : ClosedMeander (2 * h) → ClosedMeander (2 * h)) :=
  { y : ClosedMeander (2 * h) // Returns y.1.2 (2 * h) ∧ A y = y }
  deriving Fintype, DecidableEq

private def seamEquiv (h : ℕ) (hh : 0 < h) (c : Proper (2 * h) → Proper (2 * h))
    (A : ClosedMeander (2 * h) → ClosedMeander (2 * h))
    (idx : ∀ x, (c x).1.2.val = 2 * h - x.1.2.val)
    (act : ∀ x, ClosedMeander.actRot _ h (c x).1.1 = A (ClosedMeander.actRot _ h x.1.1)) :
    { x // c x = x } ≃ Seam h A := by
  let r := ClosedMeander.actRot (2 * h) h
  have middle (x : Proper (2 * h)) (hx : c x = x) : x.1.2.val = h := by
    have H := idx x
    rw [hx] at H
    have := x.1.2.isLt
    omega
  refine
    { toFun := fun x ↦ ⟨r x.1.1.1, (rotate_preserves _ h (by omega) _).mp
        ((congrArg (fun k ↦ Preserves (Band k) x.1.1.1.1.2.toFun) (middle x.1 x.2)).mp x.1.2.2),
        (act x.1).symm.trans (congrArg (fun z ↦ r z.1.1) x.2)⟩
      invFun := fun y ↦ ?_
      left_inv := ?_
      right_inv := ?_ }
  · let k : Fin (2 * h) := ⟨h, by omega⟩
    let x : Proper (2 * h) := ⟨(r.symm y.1, k), hh, (rotate_preserves _ h (by omega) _).mpr
      (show Returns (r (r.symm y.1)).1.2 _ by simpa only [Equiv.apply_symm_apply] using y.2.1)⟩
    refine ⟨x, Subtype.ext (Prod.ext (r.injective ?_) (Fin.ext ?_))⟩
    · change r (c x).1.1 = r (r.symm y.1)
      rw [act, Equiv.apply_symm_apply]
      exact y.2.2
    · rw [idx]
      change 2 * h - h = h
      omega
  · intro x
    exact Subtype.ext (Subtype.ext (Prod.ext (r.symm_apply_apply _) (Fin.ext (middle _ x.2).symm)))
  · exact fun _ ↦ Subtype.ext (r.apply_symm_apply _)

private def halfSeam (h : ℕ) (hh : 0 < h) :
    { x : Proper (2 * h) // u x = x } ≃ Seam h (ClosedMeander.actHalfTurn _) :=
  seamEquiv h hh u _ (fun _ ↦ rfl) fun x ↦ by
    have comm := Commute.pow_pow_self
      (actReflVertex (2 * h) * actReflEdge (2 * h)) h (2 * h)
    exact Subtype.ext (Prod.ext (DFunLike.congr_fun comm.eq _) (DFunLike.congr_fun comm.eq _))

private def mirrorSeam (h : ℕ) (hh : 0 < h) :
    { x : Proper (2 * h) // u (v x) = x } ≃ Seam h (ClosedMeander.actReflEdge _) :=
  seamEquiv h hh (fun x ↦ u (v x)) _ (fun _ ↦ rfl) fun x ↦
    Subtype.ext (Prod.ext (quarter_pages h x.1.1.1.1) (quarter_pages h x.1.1.1.2))

private theorem double_returns_half {n : ℕ} (Q : Page n) :
    Returns (double Q) n ↔ ∀ i, Q.partner i ≠ i := by
  have ul (i : Fin n) : ¬ (U i).val < n := by
    change ¬ 2 * n - (i.val + 1) < n
    have := i.isLt
    omega
  constructor
  · intro ret i hi
    have lt := (ret (L i)).mp i.isLt
    change (partner Q (L i)).val < n at lt
    simp only [partnerL, hi, ↓reduceIte, ul] at lt
  · intro free i
    rcases sides i with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · change _ ↔ (partner Q (L i)).val < n
      rw [partnerL]
      simp only [free i, ↓reduceIte]
      exact iff_of_true i.isLt (Q.partner i).isLt
    · change _ ↔ (partner Q (U i)).val < n
      simp only [partnerU, free i, ↓reduceIte, ul]

private theorem zero_free {n : ℕ} (P : NCPartialMatching n) :
    P.defectCount = 0 ↔ ∀ i, P i ≠ i := by simp [NCPartialMatching.defectCount]

private def mirrorOpen (h : ℕ) (hh : 0 < h) : Seam h (ClosedMeander.actReflEdge _) ≃
    OpenMeander (2 * h) where
  toFun y := by
    let p := restrictPage y.1.1.1 (congrArg (fun z : ClosedMeander _ ↦ z.1.1) y.2.2)
    let q := restrictPage y.1.1.2 (congrArg (fun z : ClosedMeander _ ↦ z.1.2) y.2.2)
    have ep : double p = y.1.1.1 := double_restrict ..
    have eq : double q = y.1.1.2 := double_restrict ..
    have hc := (double_conn (by omega) p q).mp (ep ▸ eq ▸ y.1.2)
    have free := (double_returns_half q).mp (eq ▸ y.2.1)
    have pos := hc.2.resolve_right (by simpa using free)
    have cnt := fold_counts (by omega) q p pos hc.1.symm
    exact ⟨(partialOf q, partialOf p), cnt.1, cnt.2, hc.1.symm⟩
  invFun x := by
    let p := pageOf x.1.2
    let q := pageOf x.1.1
    have conn := (double_conn (by omega) p q).mpr ⟨x.2.2.2.symm, .inl (lower_exists x)⟩
    exact ⟨⟨(double p, double q), conn⟩,
      (double_returns_half q).mpr ((zero_free x.1.1).mp (by simpa using x.2.1)),
      Subtype.ext (Prod.ext (double_refl p) (double_refl q))⟩
  left_inv y := Subtype.ext (Subtype.ext (Prod.ext
    (double_restrict _ (congrArg (fun z : ClosedMeander _ ↦ z.1.1) y.2.2))
    (double_restrict _ (congrArg (fun z : ClosedMeander _ ↦ z.1.2) y.2.2))))
  right_inv x := Subtype.ext (Prod.ext (congrArg partialOf (restrict_double (pageOf x.1.1)))
    (congrArg partialOf (restrict_double (pageOf x.1.2))))

private abbrev tile {h : ℕ} (Q : NCMatching h) := tileMatching 2 Q

private theorem tile_lift {h : ℕ} (hh : 0 < h) (Q : NCMatching h) :
    tile Q = liftMatching 2 (by decide) (by decide) Q (faceOfGap Q ⟨0, by omega⟩) := by
  rw [liftMatching_faceOfGap]
  simp [liftAtGap, actRot, tile]
  rfl

private theorem tile_invariant {h : ℕ} (hh : 0 < h) (Q : NCMatching h) :
    actHalfTurn (2 * h) (tile Q) = tile Q := by
  rw [tile_lift hh]
  exact actRot_liftMatching ..

private theorem tile_left {h : ℕ} (Q : NCMatching h) (i : Fin (2 * h)) :
    tile Q (L i) = L (Q i) := tileMatching_apply (0 : Fin 2) i Q

private theorem tile_return {h : ℕ} (Q : NCMatching h) : Returns (tile Q) (2 * h) := by
  rw [show (tile Q).toFun = (fullPage (tile Q)).toFun from rfl, returns_iff]
  intro x hx
  let i : Fin (2 * h) := ⟨x.val, hx⟩
  change (tile Q (L i)).val < _
  rw [tile_left]
  exact (Q i).isLt

private def tileBase {h : ℕ} (Q : NCMatching (2 * h)) (ret : Returns Q (2 * h)) :
    NCMatching h := by
  let f (i : Fin (2 * h)) : Fin (2 * h) := ⟨(Q (L i)).val, (ret _).mp i.isLt⟩
  have lift (i) : L (f i) = Q (L i) := rfl
  refine ⟨f, fun i ↦ (leq _ _).mp ?_, fun i h ↦ Q.no_fixed _ (congrArg L h), ?_⟩
  · rw [lift, lift, Q.involutive]
  · intro a b c d ab bc cd ac bd
    exact Q.noncrossing (L a) (L b) (L c) (L d) ab bc cd (congrArg L ac) (congrArg L bd)

private theorem recover_tile {h : ℕ} (hh : 0 < h) (Q : NCMatching (2 * h))
    (fix : actHalfTurn (2 * h) Q = Q) (ret : Returns Q (2 * h)) :
    tile (tileBase Q ret) = Q := by
  let R := halfTurnPerm (2 * h)
  have comm (P : NCMatching (2 * h)) (hf : actHalfTurn _ P = P) (i) : P (R i) = R (P i) := by
    have e := congrArg (fun A : NCMatching (2 * h) ↦ A (R i)) hf
    rw [actHalfTurn_apply] at e
    simpa only [R, halfTurnPerm_involutive _ _] using e.symm
  have left (i) : tile (tileBase Q ret) (L i) = Q (L i) := tile_left ..
  apply NCMatching.ext
  funext x
  by_cases hx : x.val < 2 * h
  · exact left ⟨x.val, hx⟩
  · let i : Fin (2 * h) := ⟨x.val - 2 * h, by have := x.isLt; omega⟩
    have eqn : x = R (L i) := by
      apply Fin.ext
      rw [halfTurnPerm_val]
      change x.val = if i.val < 2 * h then i.val + 2 * h else _
      simp only [i.isLt, ↓reduceIte, i]
      omega
    rw [eqn, comm _ (tile_invariant hh _), comm _ fix, left]

private theorem tileBase_tile {h : ℕ} (Q : NCMatching h) :
    tileBase (tile Q) (tile_return Q) = Q := by
  apply NCMatching.ext
  funext i
  exact (leq _ _).mp (tile_left Q i)

private abbrev FaceChoice (h : ℕ) :=
  (y : ClosedMeander h) × { f : Face y.1.1 // f.color = true }

private def tileSeam (h : ℕ) (hh : 0 < h) :
    FaceChoice h ≃ Seam h (ClosedMeander.actHalfTurn _) := by
  let e := rotInvariantEquiv 2 h (by decide) (by decide) hh
  let up (P : NCMatching h) := liftMatching 2 (by decide) (by decide) P
  have conn (P Q : NCMatching h) (f : Face P) :
      IsOverlayConnected (up P f) (tile Q) ↔ IsOverlayConnected P Q ∧ f.color = true := by
    rw [tile_lift hh]
    apply (isOverlayConnected_liftMatching_pow_two_iff 1 (by decide) hh P Q f _).trans
    have hz : (faceOfGap Q ⟨0, by omega⟩).color = false := rfl
    rw [hz]
    cases f.color <;> simp
  let F := { P : NCMatching (2 * h) // actHalfTurn (2 * h) P = P }
  let B := { Q : NCMatching (2 * h) // actHalfTurn (2 * h) Q = Q ∧ Returns Q (2 * h) }
  let lower : NCMatching h ≃ B :=
    ⟨fun Q ↦ ⟨tile Q, tile_invariant hh Q, tile_return Q⟩,
      fun Q ↦ tileBase Q.1 Q.2.2, tileBase_tile, fun Q ↦ Subtype.ext
        (recover_tile hh Q.1 Q.2.1 Q.2.2)⟩
  let b : ((P : NCMatching h) × Face P) × NCMatching h ≃ F × B := e.symm.prodCongr lower
  let good (z : ((P : NCMatching h) × Face P) × NCMatching h) :=
    IsOverlayConnected z.1.1 z.2 ∧ z.1.2.color = true
  let good' (z : F × B) := IsOverlayConnected z.1.1 z.2.1
  let left : FaceChoice h ≃ { z // good z } :=
    ⟨fun x ↦ ⟨(⟨x.1.1.1, x.2.1⟩, x.1.1.2), x.1.2, x.2.2⟩,
      fun z ↦ ⟨⟨(z.1.1.1, z.1.2), z.2.1⟩, z.1.1.2, z.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let right : { z // good' z } ≃ Seam h (ClosedMeander.actHalfTurn _) :=
    ⟨fun z ↦ ⟨⟨(z.1.1.1, z.1.2.1), z.2⟩, z.1.2.2.2,
        Subtype.ext (Prod.ext z.1.1.2 z.1.2.2.1)⟩,
      fun y ↦ ⟨(⟨y.1.1.1, congrArg (fun z : ClosedMeander _ ↦ z.1.1) y.2.2⟩,
        ⟨y.1.1.2, congrArg (fun z : ClosedMeander _ ↦ z.1.2) y.2.2, y.2.1⟩), y.1.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact left.trans ((b.subtypeEquiv (p := good) (q := good')
    (fun z ↦ (conn z.1.1 z.2 z.1.2).symm)).trans right)

private theorem half_card (h : ℕ) (hh : 0 < h) :
    Fintype.card { x : Proper (2 * h) // u x = x } = ((h + 1) * closedMeanderCount h) / 2 := by
  rw [Fintype.card_congr ((halfSeam h hh).trans (tileSeam h hh).symm), Fintype.card_sigma]
  change (∑ x : ClosedMeander h, whiteFaceCount x.1.1) = _
  have swap (x : ClosedMeander h) : whiteFaceCount ((pageSwap h x).1.1) = blackFaceCount x.1.1 :=
    whiteFaceCount_snd_eq_blackFaceCount_fst hh x
  have eqsum := Equiv.sum_comp (pageSwap h) (fun x : ClosedMeander h ↦ whiteFaceCount x.1.1)
  simp only [swap] at eqsum
  have total : (∑ x : ClosedMeander h, blackFaceCount x.1.1) +
      (∑ x : ClosedMeander h, whiteFaceCount x.1.1) = (h + 1) * closedMeanderCount h := by
    simp [← Finset.sum_add_distrib, blackFaceCount_add_whiteFaceCount hh, closedMeanderCount,
      hh.ne', Nat.mul_comm]
  omega

/-- On the fixed set of the product, the half-turn fixes exactly the joint fixed points. -/
private theorem joint_parity (n : ℕ) :
    Fintype.card { x : Proper n // u (v x) = x } ≡
      Fintype.card { x : Proper n // u x = x ∧ v x = x } [MOD 2] := by
  let f (x : { x : Proper n // u (v x) = x }) : { x : Proper n // u (v x) = x } :=
    ⟨u x.1, by rw [← (commute_uv n x.1), x.2]⟩
  let e : { x // f x = x } ≃ { x : Proper n // u x = x ∧ v x = x } :=
    ⟨fun x ↦ by
      have hu : u x.1.1 = x.1.1 := congrArg Subtype.val x.2
      have hv := congrArg u x.1.2
      rw [exchange_twice n, hu] at hv
      exact ⟨x.1.1, hu, hv⟩,
      fun x ↦ ⟨⟨x.1, by rw [x.2.2, x.2.1]⟩, Subtype.ext x.2.1⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← Fintype.card_congr e]
  exact card_mod_two_of_involution f (fun x ↦ Subtype.ext (exchange_twice n x.1))

end OpenFold

/-- Klein four reduction of the even half-order to exterior weights and smaller meanders. -/
theorem openMeanderCount_four_mul_mod_four_reduction (h : ℕ) (hh : 1 ≤ h) :
    openMeanderCount (4 * h) + 2 * openMeanderCount h ≡
      closedMeanderCount (2 * h) + openExteriorWeight h + ((h + 1) * closedMeanderCount h) / 2 +
        openMeanderCount (2 * h) [MOD 4] := by
  have count := OpenFold.proper_count (2 * h) (by omega)
  have burn := card_mod_four_of_klein_four_general (@OpenFold.u (2 * h)) OpenFold.v
    (OpenFold.exchange_twice _) (OpenFold.reversal_twice _) (OpenFold.commute_uv _)
  have joint := OpenFold.joint_parity (2 * h)
  have mirror := Fintype.card_congr ((OpenFold.mirrorSeam h hh).trans (OpenFold.mirrorOpen h hh))
  have mir : Fintype.card { x : OpenFold.Proper (2 * h) // OpenFold.u (OpenFold.v x) = x } =
      openMeanderCount (2 * h) := by
    simpa [openMeanderCount, show h ≠ 0 by omega] using mirror
  rw [OpenFold.half_card h hh, OpenFold.v_card h hh, mir] at burn
  rw [mir] at joint
  have parity := OpenFold.double_parity h hh
  rw [show 2 * (2 * h) = 4 * h by omega] at count
  unfold Nat.ModEq at *
  omega

end ModuloFourMeanders
