import Mathlib.Tactic.Abel
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import ModuloFourMeanders.Core.Defs
import ModuloFourMeanders.Core.Symmetry
import ModuloFourMeanders.Mod4.EvenClosed
import ModuloFourMeanders.Mod4.OddBridge
import ModuloFourMeanders.Mod4.ClosedForms

/-!
# Unordered Closed Meanders Modulo 4

Determines the modulo-4 residue of unordered closed meanders
`unorderedClosedMeanderCount (2 ^ a * t) = closedMeanderCount (2 ^ a * t) / 2`
for all `a ≥ 1` and odd `t ≥ 1`, and consequently evaluates the rotational-quotient
term `((h + 1) * closedMeanderCount h) / 2 [MOD 4]` needed for `Open(4h) mod 4`.
-/

namespace ModuloFourMeanders

/-- A connected ordered pair with a marked face of opposite color on each page. -/
def AnnularMeander (m : ℕ) :=
  { x : (pq : ClosedMeander m) × Face pq.1.1 × Face pq.1.2 // x.2.1.color ≠ x.2.2.color }
  deriving Fintype, DecidableEq

/-- Number of opposite-color marked meanders, with the empty order counted as zero. -/
def annularMeanderCount (m : ℕ) : ℕ := if m = 0 then 0 else Fintype.card (AnnularMeander m)

private abbrev Colored {m : ℕ} (P : NCMatching m) (b : Bool) := { f : Face P // f.color = b }

private def oppositeEquiv {m : ℕ} (P Q : NCMatching m) :
    { x : Face P × Face Q // x.1.color ≠ x.2.color } ≃
      (Colored P false × Colored Q true) ⊕ (Colored P true × Colored Q false) where
  toFun x := if h : x.1.1.color = false then
    .inl (⟨_, h⟩, ⟨_, by have := x.2; revert this; rw [h]; cases x.1.2.color <;> decide⟩)
    else .inr (⟨_, by simpa using h⟩,
      ⟨x.1.2, by have := x.2; simp_all⟩)
  invFun
    | .inl (f, g) => ⟨(f.1, g.1), by simp [f.2, g.2]⟩
    | .inr (f, g) => ⟨(f.1, g.1), by simp [f.2, g.2]⟩
  left_inv x := by by_cases h : x.1.1.color = false <;> simp [h]
  right_inv := by rintro (⟨f, g⟩ | ⟨f, g⟩) <;> simp [f.2]

/-- Sum over ordered closed meanders, splitting the two possible marked colors. -/
theorem annularMeanderCount_eq_sum (m : ℕ) (hm : 1 ≤ m) :
    annularMeanderCount m = ∑ pq : ClosedMeander m,
      (blackFaceCount pq.1.1 ^ 2 + whiteFaceCount pq.1.1 ^ 2) := by
  let e : AnnularMeander m ≃ (pq : ClosedMeander m) ×
      { x : Face pq.1.1 × Face pq.1.2 // x.1.color ≠ x.2.color } :=
    { toFun := fun x ↦ ⟨x.1.1, x.1.2, x.2⟩
      invFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  simp only [annularMeanderCount, show m ≠ 0 by omega, ↓reduceIte]
  rw [Fintype.card_congr e, Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro pq _
  rw [Fintype.card_congr (oppositeEquiv ..), Fintype.card_sum, Fintype.card_prod,
    Fintype.card_prod]
  change blackFaceCount _ * whiteFaceCount _ + whiteFaceCount _ * blackFaceCount _ = _
  rw [whiteFaceCount_snd_eq_blackFaceCount_fst hm pq,
    blackFaceCount_snd_eq_whiteFaceCount_fst hm pq, sq, sq]

/-- At order one the unique pair has two choices of opposite marks. -/
theorem annularMeanderCount_one : annularMeanderCount 1 = 2 := by
  rw [annularMeanderCount_eq_sum 1 (by decide)]
  decide

private abbrev MarkedPage (m : ℕ) := (P : NCMatching m) × Face P

private def annularPairs (m : ℕ) : AnnularMeander m ≃
    { x : MarkedPage m × MarkedPage m //
      IsOverlayConnected x.1.1 x.2.1 ∧ x.1.2.color ≠ x.2.2.color } where
  toFun x := ⟨(⟨_, x.1.2.1⟩, ⟨_, x.1.2.2⟩), x.1.1.2, x.2⟩
  invFun x := ⟨⟨⟨(_, _), x.2.1⟩, x.1.1.2, x.1.2.2⟩, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def rotFixedPairs (n k : ℕ) :
    { x : ClosedMeander n // ClosedMeander.actRot n k x = x } ≃
      { x : { P // actRot n k P = P } × { Q // actRot n k Q = Q } //
        IsOverlayConnected x.1.1 x.2.1 } where
  toFun x := ⟨(⟨_, congrArg (fun p : ClosedMeander n ↦ p.1.1) x.2⟩,
    ⟨_, congrArg (fun p : ClosedMeander n ↦ p.1.2) x.2⟩), x.1.2⟩
  invFun x := ⟨⟨(_, _), x.2⟩, Subtype.ext (Prod.ext x.1.1.2 x.1.2.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Fixed connected lifts correspond to connected bases with opposite-color marks. -/
def rotFixedAnnularEquiv (a t : ℕ) (ha : 1 ≤ a) (ht : 1 ≤ t) :
    { pq : ClosedMeander (2 ^ a * t) // ClosedMeander.actRot _ (2 * t) pq = pq } ≃
      AnnularMeander t := by
  let e := (rotInvariantEquiv (2 ^ a) t (dvd_pow_self _ (by omega)) (Nat.two_pow_pos _) ht).symm
  let d := (e.prodCongr e).subtypeEquiv (p := fun x : MarkedPage t × MarkedPage t ↦
    IsOverlayConnected x.1.1 x.2.1 ∧ x.1.2.color ≠ x.2.2.color)
    (q := fun x ↦ IsOverlayConnected x.1.1 x.2.1)
    (fun x ↦ (isOverlayConnected_liftMatching_pow_two_iff a ha ht _ _ x.1.2 x.2.2).symm)
  exact (rotFixedPairs _ _).trans (d.symm.trans (annularPairs t).symm)

private def swapSetoid (n : ℕ) : Setoid (ClosedMeander n) where
  r x y := x = y ∨ pageSwap n x = y
  iseqv := {
    refl := fun _ ↦ Or.inl rfl
    symm := by rintro x y (rfl | rfl); exacts [Or.inl rfl, Or.inr rfl]
    trans := by rintro x y z (rfl | rfl) (rfl | rfl) <;> first | left; rfl | right; rfl }

/-- The two possible orderings of the pages represent the same unordered meander. -/
def UnorderedClosedMeander (n : ℕ) := Quotient (swapSetoid n)

private def forgetOrder {n : ℕ} (x : ClosedMeander n) : UnorderedClosedMeander n :=
  Quotient.mk _ x

noncomputable instance (n : ℕ) : Fintype (UnorderedClosedMeander n) := by
  classical
  exact Fintype.ofSurjective forgetOrder Quotient.mk_surjective

noncomputable instance (n : ℕ) : DecidableEq (UnorderedClosedMeander n) := Classical.decEq _

/-- Rotation on the quotient by page swap. -/
def unorderedRot (n k : ℕ) : Equiv.Perm (UnorderedClosedMeander n) :=
  Quotient.congr (ClosedMeander.actRot n k) (by
    intro x y
    change (x = y ∨ pageSwap n x = y) ↔ _
    change _ ↔ (ClosedMeander.actRot n k x = ClosedMeander.actRot n k y ∨
      ClosedMeander.actRot n k (pageSwap n x) = ClosedMeander.actRot n k y)
    simp)

private theorem unorderedRot_pow (n k l : ℕ) (x : ClosedMeander n) :
    (unorderedRot n k ^ l) (forgetOrder x) = forgetOrder (ClosedMeander.actRot n (k * l) x) := by
  induction l with
  | zero =>
    simp only [pow_zero, mul_zero]
    rfl
  | succ l ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, Nat.mul_succ]
    apply congrArg forgetOrder
    apply Subtype.ext
    apply Prod.ext <;> simp only [ClosedMeander.actRot, actRot, mul_comm k l,
      add_comm (l * k) k, pow_add] <;> rfl

/-- Rotating by one base half-period has order dividing twice the number of sheets. -/
theorem unorderedRot_period (a t : ℕ) :
    unorderedRot (2 ^ a * t) t ^ (2 ^ (a + 1)) = 1 := by
  let n := 2 ^ a * t
  have step : t * 2 ^ (a + 1) = 2 * n := by dsimp [n]; ring
  have hr : rotPerm n (2 * n) = 1 := by
    ext1 i
    apply Fin.ext
    simp [rotPerm_val, Nat.mod_eq_of_lt i.isLt]
  have hP (P : NCMatching n) : actRot n (2 * n) P = P := by
    ext i
    simp [actRot_apply, hr]; rfl
  ext1 u
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective u
  change (unorderedRot n t ^ _) (forgetOrder x) = forgetOrder x
  rw [unorderedRot_pow, step]
  exact congrArg forgetOrder (Subtype.ext (Prod.ext (hP _) (hP _)))

private theorem evenRot_no_swap (n t : ℕ) (hn : 1 ≤ n) (he : 2 ∣ n) (x : ClosedMeander n) :
    pageSwap n (ClosedMeander.actRot n (2 * t) x) ≠ x := by
  intro eq
  have h : actRot n (2 * t) x.1.1 = x.1.2 := congrArg (fun z : ClosedMeander n ↦ z.1.2) eq
  have e := (faceActRot (2 * t) x.1.1).subtypeEquiv (p := fun f ↦ f.color = false)
    (q := fun f ↦ f.color = false) (fun f ↦ by simp)
  have hc : blackFaceCount x.1.1 = blackFaceCount (actRot n (2 * t) x.1.1) := Fintype.card_congr e
  rw [h, blackFaceCount_snd_eq_whiteFaceCount_fst hn x] at hc
  have := blackFaceCount_add_whiteFaceCount hn x.1.1
  omega

private noncomputable def orderEquiv {n : ℕ} (hn : 2 ≤ n) :
    Bool × UnorderedClosedMeander n ≃ ClosedMeander n where
  toFun x := cond x.1 (pageSwap n x.2.out) x.2.out
  invFun x := (decide (x ≠ (forgetOrder x).out), forgetOrder x)
  left_inv := by
    rintro ⟨b, u⟩
    have ho : forgetOrder u.out = u := Quotient.out_eq _
    have hs : forgetOrder (pageSwap n u.out) = u := by
      exact (Quotient.sound (s := swapSetoid n) (a := pageSwap n u.out)
        (b := u.out) (Or.inr rfl)).trans ho
    cases b <;> simp [ho, hs, pageSwap_no_fixed hn]
  right_inv x := by
    have h : (forgetOrder x).out = x ∨ pageSwap n (forgetOrder x).out = x :=
      Quotient.exact (s := swapSetoid n) (b := x) (Quotient.out_eq (forgetOrder x))
    by_cases hx : x = (forgetOrder x).out
    · simp [hx.symm]
    · simp [hx, h.resolve_left (Ne.symm hx)]

/-- Each unordered closed meander of order at least two has two orderings. -/
theorem closedMeanderCount_eq_twice_unordered (n : ℕ) (hn : 2 ≤ n) :
    closedMeanderCount n = 2 * Fintype.card (UnorderedClosedMeander n) := by
  simpa [closedMeanderCount, show n ≠ 0 by omega] using (Fintype.card_congr (orderEquiv hn)).symm

private theorem unorderedRot_fixed_iff (n t : ℕ) (hn : 1 ≤ n) (he : 2 ∣ n)
    (x : ClosedMeander n) :
    (unorderedRot n t ^ 2) (forgetOrder x) = forgetOrder x ↔
      ClosedMeander.actRot n (2 * t) x = x := by
  rw [unorderedRot_pow, mul_comm]
  exact ⟨fun h ↦ (Quotient.exact h : _ ∨ _).resolve_right (evenRot_no_swap n t hn he x),
    congrArg forgetOrder⟩

private theorem rotFixed_card (n t : ℕ) (hn : 2 ≤ n) (he : 2 ∣ n) :
    Fintype.card { x : ClosedMeander n // ClosedMeander.actRot n (2 * t) x = x } =
      2 * Fintype.card { u // (unorderedRot n t ^ 2) u = u } := by
  let d := orderEquiv hn
  let e := d.subtypeEquiv (p := fun x ↦ (unorderedRot n t ^ 2) x.2 = x.2)
    (q := fun x ↦ ClosedMeander.actRot n (2 * t) x = x) (fun x ↦ by
      have h := congrArg Prod.snd (d.symm_apply_apply x)
      change forgetOrder (d x) = x.2 at h
      rw [← h]
      exact unorderedRot_fixed_iff n t (by omega) he _)
  let g : { x : Bool × UnorderedClosedMeander n // (unorderedRot n t ^ 2) x.2 = x.2 } ≃
      Bool × { u // (unorderedRot n t ^ 2) u = u } :=
    { toFun := fun x ↦ (x.1.1, ⟨x.1.2, x.2⟩)
      invFun := fun x ↦ ⟨(x.1, x.2.1), x.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  simpa using Fintype.card_congr (e.symm.trans g)

/-- Number of unordered closed meanders (modulo page exchange), zero at order zero. -/
noncomputable def unorderedClosedMeanderCount (n : ℕ) : ℕ :=
  if n = 0 then 0 else Fintype.card (UnorderedClosedMeander n)

private theorem closedMeanderCount_pow_two_mul_mod_eight (a t : ℕ) (ha : 1 ≤ a) (ht : t % 2 = 1) :
    closedMeanderCount (2 ^ a * t) ≡ annularMeanderCount t [MOD 8] := by
  let n := 2 ^ a * t
  have hd : 2 ∣ n := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : a ≠ 0)) _
  have ht' : 1 ≤ t := by omega
  have hn : 2 ≤ n := Nat.le_of_dvd (Nat.mul_pos (Nat.two_pow_pos _) ht') hd
  have h := card_mod_four_of_pow_two_perm (unorderedRot n t) a (unorderedRot_period a t)
  have h' := h.mul_left' 2
  rw [← closedMeanderCount_eq_twice_unordered n hn, ← rotFixed_card n t hn hd,
    Fintype.card_congr (rotFixedAnnularEquiv a t ha ht')] at h'
  simpa [annularMeanderCount, show t ≠ 0 by omega] using h'

/-! ## The actions on marked pages

A symmetry relabels both endpoints and gaps. Keeping both permutations makes composition on
quotient faces verifiable on a representative gap.
-/

private structure Motion (n : ℕ) where
  page : NCMatching n → NCMatching n
  site : Equiv.Perm (Fin (2 * n))
  gap : Fin (2 * n) → Fin (2 * n)
  face (P : NCMatching n) : Face P → Face (page P)
  onSite (P : NCMatching n) (i : Fin (2 * n)) : page P (site i) = site (P i)
  onGap (P : NCMatching n) (i : Fin (2 * n)) :
    face P (faceOfGap P i) = faceOfGap (page P) (gap i)

private def Motion.mark {n : ℕ} (A : Motion n) (x : MarkedPage n) : MarkedPage n :=
  ⟨A.page x.1, A.face x.1 x.2⟩

private def Motion.comp {n : ℕ} (A B : Motion n) : Motion n where
  page := A.page ∘ B.page
  site := A.site * B.site
  gap := A.gap ∘ B.gap
  face P := A.face _ ∘ B.face P
  onSite P i := (A.onSite _ _).trans (congrArg A.site (B.onSite P i))
  onGap P i := (congrArg (A.face _) (B.onGap P i)).trans (A.onGap _ _)

private def identityMotion (n : ℕ) : Motion n :=
  ⟨id, 1, id, fun _ ↦ id, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

private theorem Motion.mark_eq {n : ℕ} (A B : Motion n)
    (hs : ∀ i, A.site i = B.site i) (hg : ∀ i, A.gap i = B.gap i) : A.mark = B.mark := by
  funext ⟨P, f⟩
  obtain ⟨i, rfl⟩ := Quotient.exists_rep f
  have h : A.page P = B.page P := by
    apply NCMatching.ext
    funext j
    obtain ⟨k, rfl⟩ := A.site.surjective j
    rw [A.onSite, hs k, B.onSite, hs]
  change Sigma.mk _ (A.face P (faceOfGap P i)) = Sigma.mk _ (B.face P (faceOfGap P i))
  rw [A.onGap, B.onGap, h, hg]

private def rotateMotion (n k : ℕ) : Motion n where
  page := actRot n k
  site := rotPerm n k
  gap := rotPerm n k
  face := fun P ↦ faceActRot k P
  onSite P i := by rw [actRot_apply, Equiv.symm_apply_apply]
  onGap _ _ := rfl

private def edgeMotion (n : ℕ) : Motion n where
  page := actReflEdge n
  site := reflEdgePerm n
  gap := reflVertexPerm n
  face := fun P ↦ faceActReflEdge P
  onSite P i := by change Fin.rev (P (Fin.rev (Fin.rev i))) = _; rw [Fin.rev_rev]; rfl
  onGap _ _ := rfl

private def vertexMotion (n : ℕ) : Motion n where
  page := actReflVertex n
  site := reflVertexPerm n
  gap := rotPerm n 1 ∘ reflVertexPerm n
  face := fun P ↦ faceActReflVertex P
  onSite P i := by
    change reflVertexPerm n (P ((reflVertexPerm n).symm (reflVertexPerm n i))) = _
    rw [Equiv.symm_apply_apply]
  onGap P i := by
    have cast_gap {A B : NCMatching n} (h : A = B) (j : Fin (2 * n)) :
        Equiv.cast (congrArg Face h) (faceOfGap A j) = faceOfGap B j := by subst B; rfl
    apply cast_gap
    exact congrArg (actReflVertex n) ((actReflEdge n).symm_apply_apply P)

private abbrev halfMotion (n : ℕ) := rotateMotion n n
private abbrev oddMotion (n : ℕ) := (halfMotion n).comp (vertexMotion n)

section Coordinates

variable {n : ℕ} [NeZero n]

open Fin.NatCast

private theorem rot_coord (k : ℕ) (i : Fin (2 * n)) : rotPerm n k i = i + k := by
  apply Fin.ext
  simp [rotPerm_val, Fin.val_add, Nat.add_mod_mod]

private theorem vertex_coord (i : Fin (2 * n)) : reflVertexPerm n i = -i := by
  apply Fin.ext
  change (if h : i.val = 0 then i else ⟨2 * n - i.val, _⟩ : Fin (2 * n)).val = _
  by_cases h : i.val = 0
  · simp [h, Fin.neg_def]
  · simp [h, Fin.neg_def, Nat.mod_eq_of_lt (by omega : 2 * n - i.val < 2 * n)]

private theorem half_add : (n : Fin (2 * n)) + n = 0 := by
  rw [← Nat.cast_add, ← two_mul]
  exact Fin.natCast_self _

private theorem half_neg : -(n : Fin (2 * n)) = n := neg_eq_iff_add_eq_zero.mpr half_add

private theorem half_twice : Function.Involutive (halfMotion n).mark := by
  apply congrFun (Motion.mark_eq ((halfMotion n).comp (halfMotion n)) (identityMotion n) ?_ ?_)
  all_goals intro i; change rotPerm n n (rotPerm n n i) = i
            simp only [rot_coord, add_assoc, half_add, add_zero]

private theorem vertex_twice : Function.Involutive (vertexMotion n).mark := by
  apply congrFun (Motion.mark_eq ((vertexMotion n).comp (vertexMotion n)) (identityMotion n) ?_ ?_)
  · intro i
    exact (reflVertexPerm n).symm_apply_apply i
  · intro i
    change rotPerm n 1 (reflVertexPerm n (rotPerm n 1 (reflVertexPerm n i))) = i
    simp [rot_coord, vertex_coord]

private theorem half_vertex_commute :
    Function.Commute (halfMotion n).mark (vertexMotion n).mark := by
  apply congrFun (Motion.mark_eq ((halfMotion n).comp (vertexMotion n))
    ((vertexMotion n).comp (halfMotion n)) ?_ ?_)
  · intro i
    change rotPerm n n (reflVertexPerm n i) = reflVertexPerm n (rotPerm n n i)
    simp [rot_coord, vertex_coord, half_neg, add_comm]
  · intro i
    change rotPerm n n (rotPerm n 1 (reflVertexPerm n i)) =
      rotPerm n 1 (reflVertexPerm n (rotPerm n n i))
    simp [rot_coord, vertex_coord, half_neg, add_comm, add_assoc]

end Coordinates

private abbrev topMark {n : ℕ} (x : AnnularMeander n) : MarkedPage n := ⟨_, x.1.2.1⟩
private abbrev botMark {n : ℕ} (x : AnnularMeander n) : MarkedPage n := ⟨_, x.1.2.2⟩

private theorem annular_ext {n : ℕ} {x y : AnnularMeander n}
    (h : topMark x = topMark y) (k : botMark x = botMark y) : x = y :=
  (annularPairs n).injective (Subtype.ext (Prod.ext h k))

/-- Rotate the two marked pages by half a turn. -/
def annularHalfTurn (n : ℕ) (x : AnnularMeander n) : AnnularMeander n :=
  ⟨⟨ClosedMeander.actHalfTurn n x.1.1, faceActHalfTurn _ x.1.2.1, faceActHalfTurn _ x.1.2.2⟩, by
    change (faceActHalfTurn _ _).color ≠ (faceActHalfTurn _ _).color
    intro h
    rw [faceActHalfTurn_color, faceActHalfTurn_color] at h
    exact x.2 (Bool.xor_left_inj.mp h)⟩

/-- Reflect both marked pages in the vertex axis. -/
def annularReflVertex (n : ℕ) (x : AnnularMeander n) : AnnularMeander n :=
  ⟨⟨ClosedMeander.actReflVertex n x.1.1, faceActReflVertex _ x.1.2.1, faceActReflVertex _ x.1.2.2⟩,
    by
      change (faceActReflVertex _ _).color ≠ (faceActReflVertex _ _).color
      intro h
      rw [faceActReflVertex_color, faceActReflVertex_color] at h
      exact x.2 (Bool.not_inj h)⟩

/-- Exchange the pages together with their marked faces. -/
def annularPageSwap (n : ℕ) (x : AnnularMeander n) : AnnularMeander n :=
  ⟨⟨pageSwap n x.1.1, x.1.2.2, x.1.2.1⟩, Ne.symm x.2⟩

private theorem emptyCard {α : Type*} [Fintype α] [DecidableEq α] (f : α → α)
    (h : ∀ x, f x ≠ x) : Fintype.card { x // f x = x } = 0 :=
  Fintype.card_eq_zero_iff.mpr ⟨fun x ↦ h x.1 x.2⟩

private theorem mark_color_congr {n : ℕ} {x y : MarkedPage n} (h : x = y) :
    x.2.color = y.2.color := congrArg (fun z : MarkedPage n ↦ z.2.color) h

private def extendMark {n : ℕ} (A : Motion n) (x : MarkedPage n)
    (hc : IsOverlayConnected x.1 (A.page x.1)) (hd : x.2.color ≠ (A.face x.1 x.2).color) :
    AnnularMeander n := ⟨⟨⟨(_, _), hc⟩, x.2, A.face _ x.2⟩, hd⟩

private theorem twisted_card {n : ℕ} (hn : 1 ≤ n) (A : Motion n)
    (f : AnnularMeander n → AnnularMeander n) (g : ClosedMeander n → ClosedMeander n)
    (first : ∀ x, topMark (f x) = A.mark (botMark x))
    (second : ∀ x, botMark (f x) = A.mark (topMark x))
    (first' : ∀ x, (g x).1.1 = A.page x.1.2) (second' : ∀ x, (g x).1.2 = A.page x.1.1)
    (inv : Function.Involutive A.mark) (flip : ∀ x : MarkedPage n,
      x.2.color ≠ (A.mark x).2.color) :
    Fintype.card { x // f x = x } = (n + 1) * Fintype.card { x // g x = x } := by
  let B := { P : NCMatching n // IsOverlayConnected P (A.page P) }
  have invP (P : NCMatching n) : A.page (A.page P) = P :=
    congrArg Sigma.fst (inv ⟨P, faceOfGap P ⟨0, by omega⟩⟩)
  let e : B ≃ { x // g x = x } :=
    { toFun := fun p ↦ ⟨⟨(_, _), p.2⟩, Subtype.ext (Prod.ext ((first' _).trans (invP _))
        (second' _))⟩
      invFun := fun x ↦ ⟨x.1.1.1, by
        have h := (second' x.1).symm.trans (congrArg (fun y : ClosedMeander n ↦ y.1.2) x.2)
        rw [h]; exact x.1.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ Subtype.ext (Subtype.ext (Prod.ext rfl ((second' x.1).symm.trans
        (congrArg (fun y : ClosedMeander n ↦ y.1.2) x.2)))) }
  let d : ((P : B) × Face P.1) ≃ { x // f x = x } :=
    { toFun := fun p ↦
        let z := extendMark A ⟨p.1.1, p.2⟩ p.1.2 (flip _)
        ⟨z, annular_ext ((first z).trans (inv _)) (second z)⟩
      invFun := fun x ↦ ⟨⟨(topMark x.1).1, by
        have h := congrArg Sigma.fst ((second x.1).symm.trans (congrArg botMark x.2))
        change A.page x.1.1.1.1.1 = x.1.1.1.1.2 at h
        rw [h]; exact x.1.1.1.2⟩, x.1.1.2.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ Subtype.ext (annular_ext rfl
        ((second x.1).symm.trans (congrArg botMark x.2))) }
  classical
  let : Fintype B := Fintype.ofEquiv _ e.symm
  have faces (P : B) : Fintype.card (Face P.1) = n + 1 := by
    have h := Fintype.card_congr (Equiv.sumCompl (fun f : Face P.1 ↦ f.color = false))
    have eq : { f : Face P.1 // ¬f.color = false } ≃ Colored P.1 true :=
      Equiv.subtypeEquivRight (fun _ ↦ by simp)
    rw [Fintype.card_sum, Fintype.card_congr eq] at h
    exact h.symm.trans (blackFaceCount_add_whiteFaceCount hn _)
  rw [← Fintype.card_congr d, Fintype.card_sigma]
  simp [faces, mul_comm, Fintype.card_congr e]

/-! ## Chords fixed by the standard edge reflection

Orient the overlay cycle by taking the upper edge at an even site and the lower edge at an
odd site. Reflection reverses this walk. Two fixed upper edges would have even initial sites
half a cycle apart, which is impossible when the half-period is odd.
-/

private def siteBit {n : ℕ} (i : Fin (2 * n)) : Bool := i.val % 2 == 1

private theorem partner_bit {n : ℕ} (P : NCMatching n) (i : Fin (2 * n)) :
    siteBit (P i) = !siteBit i := by
  have := P.parity_ne i
  apply Bool.eq_iff_iff.mpr
  simp [siteBit]
  omega

private theorem rev_bit {n : ℕ} (i : Fin (2 * n)) : siteBit i.rev = !siteBit i := by
  apply Bool.eq_iff_iff.mpr
  simp [siteBit, Fin.rev]
  omega

private def nextSite {n : ℕ} (P Q : NCMatching n) (i : Fin (2 * n)) :=
  if siteBit i then Q i else P i

private theorem next_back {n : ℕ} (P Q : NCMatching n) (i : Fin (2 * n)) :
    nextSite Q P (nextSite P Q i) = i := by
  cases h : siteBit i <;> simp [nextSite, h, partner_bit, P.involutive i, Q.involutive i]

private def overlayWalk {n : ℕ} (P Q : NCMatching n) : Equiv.Perm (Fin (2 * n)) :=
  ⟨nextSite P Q, nextSite Q P, next_back P Q, next_back Q P⟩

private theorem fixed_even_endpoint_unique {n : ℕ} (hn : n % 2 = 1) (P Q : NCMatching n)
    (conn : IsOverlayConnected P Q) (hP : actReflEdge n P = P) (hQ : actReflEdge n Q = Q)
    {i j : Fin (2 * n)} (hi : siteBit i = false) (hj : siteBit j = false)
    (pi : P i = i.rev) (pj : P j = j.rev) : i = j := by
  let W := overlayWalk P Q
  have allCycle (x y) : W.SameCycle x y := by
    induction conn x y with
    | refl => exact .rfl
    | @tail a b _ h ih =>
      have step : b = W a ∨ b = W.symm a := by
        cases hc : siteBit a <;> simpa [W, overlayWalk, nextSite, hc, or_comm] using h
      rcases step with rfl | rfl
      · exact ih.apply_right
      · exact ih.symm_apply_right
  have cyc : W.IsCycleOn (Finset.univ : Finset (Fin (2 * n))) :=
    ⟨by simp, fun x _ y _ ↦ allCycle x y⟩
  have refl (A : NCMatching n) (ha : actReflEdge n A = A) (x : Fin (2 * n)) :
      A x.rev = (A x).rev := by
    have h := (edgeMotion n).onSite A x
    change (actReflEdge n A) x.rev = _ at h
    rwa [ha] at h
  have revStep (x : Fin (2 * n)) : (W x).rev = W.symm x.rev := by
    change (nextSite P Q x).rev = nextSite Q P x.rev
    cases hb : siteBit x <;> simp [nextSite, rev_bit, hb, refl P hP, refl Q hQ]
  let J (x : Fin (2 * n)) := (W x).rev
  have revJ (x) : J (W x) = W.symm (J x) := revStep _
  have revPow (k : ℕ) (x) : (W ^ k) (J ((W ^ k) x)) = J x := by
    induction k with
    | zero => rfl
    | succ k ih =>
      conv_lhs => arg 2; arg 1; rw [pow_succ', Equiv.Perm.mul_apply]
      rw [revJ, pow_succ, Equiv.Perm.mul_apply, Equiv.apply_symm_apply, ih]
  have fixed (x) (hb : siteBit x = false) (hp : P x = x.rev) : J x = x := by
    change (nextSite P Q x).rev = x
    simp [nextSite, hb, hp]
  obtain ⟨k, hk, he⟩ := cyc.exists_pow_eq (Finset.mem_univ i) (Finset.mem_univ j)
  have ret := revPow k i
  rw [he, fixed j hj pj, fixed i hi pi, ← he, ← Equiv.Perm.mul_apply, ← pow_add] at ret
  have hd := (cyc.pow_apply_eq (Finset.mem_univ _)).mp ret
  simp only [Finset.card_univ, Fintype.card_fin] at hd
  have hkn : k < 2 * n := by simpa using hk
  have hdiv : n ∣ k := by
    rw [← two_mul] at hd
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hd
  have bit (l : ℕ) : siteBit ((W ^ l) i) = (l % 2 == 1) := by
    induction l with
    | zero => exact hi
    | succ l ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      change siteBit (nextSite P Q _) = _
      unfold nextSite
      split <;> rw [partner_bit, ih] <;> apply Bool.eq_iff_iff.mpr <;> simp <;> omega
  have hpar := bit k
  rw [he, hj] at hpar
  have hk0 : k = 0 := by
    obtain ⟨d, hd⟩ := hdiv
    have small : d < 2 := by
      by_contra! h
      have := Nat.mul_le_mul_left n h
      omega
    rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl <;> simp_all
  simpa [hk0] using he

private theorem fixed_opening_unique {n : ℕ} (hn : n % 2 = 1) (P Q : NCMatching n)
    (conn : IsOverlayConnected P Q) (hP : actReflEdge n P = P) (hQ : actReflEdge n Q = Q)
    {a b : Fin (2 * n)} (ha : a < P a) (hb : b < P b) (pa : P a = a.rev)
    (pb : P b = b.rev) : a = b := by
  let evenEnd (x : Fin (2 * n)) := if siteBit x then x.rev else x
  have evenBit (x) : siteBit (evenEnd x) = false := by
    cases h : siteBit x <;> simp [evenEnd, h, rev_bit]
  have paired (x) (hx : P x = x.rev) : P (evenEnd x) = (evenEnd x).rev := by
    have h := P.involutive x
    rw [hx] at h
    cases he : siteBit x <;> simp [evenEnd, he, hx, h]
  have eq := fixed_even_endpoint_unique hn P Q conn hP hQ (evenBit a) (evenBit b)
    (paired a pa) (paired b pb)
  rw [pa] at ha
  rw [pb] at hb
  cases x : siteBit a <;> cases y : siteBit b <;>
    simp only [evenEnd, x, y, Bool.false_eq_true, ↓reduceIte, Fin.rev_inj] at eq
  all_goals first
    | exact eq
    | have := congrArg Fin.val eq
      simp [Fin.rev, Fin.lt_def] at *
      omega

private theorem edge_mark_gap {n : ℕ} (P : NCMatching n) (hp : actReflEdge n P = P)
    (i : Fin (2 * n)) : (edgeMotion n).mark ⟨P, faceOfGap P i⟩ =
      ⟨P, faceOfGap P (reflVertexPerm n i)⟩ := by
  change Sigma.mk _ (faceOfGap (actReflEdge n P) _) = _
  rw [hp]

-- Reflection exchanges the two endpoints of an invariant opening. Its interior face
-- can be represented by the gap just after the opening or just before the closing.
private theorem reflected_opening {n : ℕ} (hn : 1 ≤ n) (P : NCMatching n)
    (hp : actReflEdge n P = P) (a : { a // a < P a }) :
    let f := openingFaceEquiv P hn (some a)
    (edgeMotion n).mark ⟨P, f⟩ = ⟨P, f⟩ → P a.1 = a.1.rev := by
  intro f hf
  have hrev (x : Fin (2 * n)) : P x.rev = (P x).rev := by
    have h := (edgeMotion n).onSite P x
    change (actReflEdge n P) x.rev = _ at h
    rwa [hp] at h
  let b : { b // b < P b } := ⟨(P a.1).rev, by
    rw [hrev, P.involutive]; exact Fin.rev_lt_rev.mpr a.2⟩
  let gap (x : { a // a < P a }) : Fin (2 * n) := ⟨x.1.val + 1,
    lt_of_le_of_lt x.2 (P x.1).isLt⟩
  have hsite : reflVertexPerm n (gap a) = a.1.rev := by
    apply Fin.ext
    change (if h : a.1.val + 1 = 0 then gap a else ⟨_, _⟩ : Fin (2 * n)).val = _
    simp [Fin.rev, gap]
  have hstep : faceStep P a.1.rev = gap b := by
    apply Fin.ext
    change (rotPerm n 1 (P a.1.rev)).val = _
    rw [rotPerm_val, hrev, Nat.mod_eq_of_lt (gap b).isLt]
  have same : faceOfGap P a.1.rev = faceOfGap P (gap b) := by
    rw [← hstep]
    exact Quotient.sound (show (faceStep P).SameCycle a.1.rev (faceStep P a.1.rev) from
      ⟨1, by simp⟩)
  change (edgeMotion n).mark ⟨P, faceOfGap P (gap a)⟩ = ⟨P, faceOfGap P (gap a)⟩ at hf
  rw [edge_mark_gap P hp, hsite, same] at hf
  have eq := (openingFaceEquiv P hn).injective
    (show openingFaceEquiv P hn (some b) = openingFaceEquiv P hn (some a) from
      sigma_mk_injective hf)
  have eb := congrArg Subtype.val (Option.some.inj eq)
  exact Fin.rev_injective (eb.trans (Fin.rev_rev a.1).symm)

private def axisGap {n : ℕ} (hn : 1 ≤ n) (b : Bool) : Fin (2 * n) :=
  ⟨if b then n else 0, by split <;> omega⟩

private theorem axis_color {n : ℕ} (hn : n % 2 = 1) (P : NCMatching n) (b : Bool) :
    (faceOfGap P (axisGap (by omega) b)).color = b := by
  change ((if b then n else 0) % 2 == 1) = b
  cases b <;> simp [hn]

private theorem axis_fixed {n : ℕ} (hn : 1 ≤ n) (P : NCMatching n)
    (hp : actReflEdge n P = P) (b : Bool) :
    (edgeMotion n).mark ⟨P, faceOfGap P (axisGap hn b)⟩ = ⟨P, faceOfGap P (axisGap hn b)⟩ := by
  rw [edge_mark_gap P hp]
  have h : reflVertexPerm n (axisGap hn b) = axisGap hn b := by
    apply Fin.ext
    change (if h : (axisGap hn b).val = 0 then _ else ⟨_, _⟩ : Fin (2 * n)).val = _
    cases b <;> simp [axisGap, show n ≠ 0 by omega]
    omega
  rw [h]

private theorem fixed_face_eq_axis {n : ℕ} (hn : n % 2 = 1) (P Q : NCMatching n)
    (conn : IsOverlayConnected P Q) (hP : actReflEdge n P = P) (hQ : actReflEdge n Q = Q)
    (f : Face P) (hf : (edgeMotion n).mark ⟨P, f⟩ = ⟨P, f⟩) :
    f = faceOfGap P (axisGap (by omega) f.color) := by
  have hp : 1 ≤ n := by omega
  let root := faceOfGap P (axisGap hp false)
  let middle := faceOfGap P (axisGap hp true)
  have distinct : middle ≠ root := fun eq ↦ by
    have h := congrArg Face.color eq
    change (faceOfGap P (axisGap hp true)).color = (faceOfGap P (axisGap hp false)).color at h
    simp only [axis_color hn] at h
    contradiction
  have inner (g : Face P) (hg : g ≠ root) (fix : (edgeMotion n).mark ⟨P, g⟩ = ⟨P, g⟩) :
      ∃ a : { i // i < P i }, P a.1 = a.1.rev ∧ g = openingFaceEquiv P hp (some a) := by
    obtain ⟨o, rfl⟩ := (openingFaceEquiv P hp).surjective g
    cases o with
    | none => exact (hg rfl).elim
    | some a => exact ⟨a, reflected_opening hp P hP a fix, rfl⟩
  by_cases eq : f = root
  · subst f
    rw [show root.color = false from axis_color hn P false]
  · obtain ⟨a, pa, ea⟩ := inner f eq hf
    obtain ⟨b, pb, eb⟩ := inner middle distinct (axis_fixed hp P hP true)
    have eq' : a = b := Subtype.ext (fixed_opening_unique hn P Q conn hP hQ a.2 b.2 pa pb)
    have ef : f = middle := ea.trans ((congrArg _ (congrArg some eq')).trans eb.symm)
    rw [ef, show middle.color = true from axis_color hn P true]

private def annularEdge {n : ℕ} (x : AnnularMeander n) : AnnularMeander n :=
  ⟨⟨ClosedMeander.actReflEdge n x.1.1, faceActReflEdge _ x.1.2.1, faceActReflEdge _ x.1.2.2⟩, by
    change (faceActReflEdge _ _).color ≠ (faceActReflEdge _ _).color
    simpa only [faceActReflEdge_color] using x.2⟩

private theorem edge_card {n : ℕ} (hn : n % 2 = 1) :
    Fintype.card { x : AnnularMeander n // annularEdge x = x } =
      2 * Fintype.card { p // ClosedMeander.actReflEdge n p = p } := by
  have hp : 1 ≤ n := by omega
  let e : (Bool × { p // ClosedMeander.actReflEdge n p = p }) ≃
      { x : AnnularMeander n // annularEdge x = x } :=
    { toFun := fun ⟨b, p⟩ ↦
        let x : AnnularMeander n := ⟨⟨p.1, faceOfGap _ (axisGap hp b),
          faceOfGap _ (axisGap hp (!b))⟩, by
            change (faceOfGap _ _).color ≠ (faceOfGap _ _).color
            rw [axis_color hn, axis_color hn]; cases b <;> decide⟩
        ⟨x, annular_ext (axis_fixed hp _ (congrArg (fun z : ClosedMeander n ↦ z.1.1) p.2) b)
          (axis_fixed hp _ (congrArg (fun z : ClosedMeander n ↦ z.1.2) p.2) (!b))⟩
      invFun := fun x ↦ ((topMark x.1).2.color, ⟨x.1.1.1, congrArg (fun y ↦ y.1.1) x.2⟩)
      left_inv := fun ⟨b, p⟩ ↦ Prod.ext (axis_color hn p.1.1.1 b) rfl
      right_inv := fun x ↦ by
        let p := x.1.1.1
        have fix := congrArg (fun z : AnnularMeander n ↦ z.1.1) x.2
        have hP := congrArg (fun z : ClosedMeander n ↦ z.1.1) fix
        have hQ := congrArg (fun z : ClosedMeander n ↦ z.1.2) fix
        have a := fixed_face_eq_axis hn _ _ p.2 hP hQ _ (congrArg topMark x.2)
        have b := fixed_face_eq_axis hn _ _ p.2.symm hQ hP _ (congrArg botMark x.2)
        have c : (!(topMark x.1).2.color) = (botMark x.1).2.color := by
          have h := x.1.2
          change (topMark x.1).2.color ≠ (botMark x.1).2.color at h
          revert h
          cases (topMark x.1).2.color <;> cases (botMark x.1).2.color <;> decide
        apply Subtype.ext
        apply annular_ext
        · exact congrArg (Sigma.mk p.1.1) a.symm
        · exact congrArg (Sigma.mk p.1.2)
            ((congrArg (fun v ↦ faceOfGap _ (axisGap hp v)) c).trans b.symm) }
  simpa using (Fintype.card_congr e).symm

private def rotateAnnular (n k : ℕ) (x : AnnularMeander n) : AnnularMeander n :=
  ⟨⟨ClosedMeander.actRot n k x.1.1, faceActRot k _ x.1.2.1, faceActRot k _ x.1.2.2⟩, by
    intro h
    change (faceActRot k _ _).color = (faceActRot k _ _).color at h
    rw [faceActRot_color, faceActRot_color] at h
    exact x.2 (Bool.xor_left_inj.mp h)⟩

private noncomputable def rotateAnnularEquiv (n k : ℕ) : Equiv.Perm (AnnularMeander n) :=
  Equiv.ofBijective (rotateAnnular n k) (Finite.injective_iff_bijective.mp (by
    intro x y h
    let e := Equiv.sigmaCongr (actRot n k) (faceActRot k)
    exact annular_ext (e.injective (congrArg topMark h)) (e.injective (congrArg botMark h))))

-- Rotation by (n - 1) / 2 conjugates the shifted axis to the standard edge axis.
private theorem odd_to_edge {n : ℕ} (hn : n % 2 = 1) :
    let T := rotateMotion n ((n - 1) / 2)
    Function.Semiconj T.mark (oddMotion n).mark (edgeMotion n).mark := by
  let : NeZero n := ⟨by omega⟩
  let d := (n - 1) / 2
  have hd : d + d + 1 = n := by dsimp [d]; omega
  open Fin.NatCast in
  have delta : (d : Fin (2 * n)) + d + 1 = n := by
    simpa only [Nat.cast_add, Nat.cast_one] using congrArg (fun z : ℕ ↦ (z : Fin (2 * n))) hd
  have edge_coord (i : Fin (2 * n)) : reflEdgePerm n i = -i - 1 := by
    apply eq_sub_iff_add_eq.mpr
    rw [← vertex_coord, ← show rotPerm n 1 (reflEdgePerm n i) = reflEdgePerm n i + 1 from
      rot_coord 1 _]
    apply Fin.ext
    rw [rotPerm_val]
    change (i.rev.val + 1) % (2 * n) = _
    change _ = (if h : i.val = 0 then i else ⟨_, _⟩ : Fin (2 * n)).val
    by_cases h : i.val = 0
    · simp [Fin.rev, h, Nat.sub_add_cancel (by have := i.isLt; omega : 1 ≤ 2 * n)]
    · simp [Fin.rev, h, Nat.mod_eq_of_lt (by have := i.isLt; omega : 2 * n - (i.val + 1) + 1 <
        2 * n)]
      omega
  apply congrFun (Motion.mark_eq ((rotateMotion n d).comp (oddMotion n))
    ((edgeMotion n).comp (rotateMotion n d)) ?_ ?_)
  · intro i
    change rotPerm n d (rotPerm n n (reflVertexPerm n i)) = reflEdgePerm n (rotPerm n d i)
    simp only [rot_coord, vertex_coord, edge_coord, neg_add_rev]
    rw [← half_neg (n := n), ← delta]
    abel
  · intro i
    change rotPerm n d (rotPerm n n (rotPerm n 1 (reflVertexPerm n i))) =
      reflVertexPerm n (rotPerm n d i)
    simp only [rot_coord, vertex_coord, neg_add_rev, Nat.cast_one]
    rw [← half_neg (n := n), ← delta]
    abel

private theorem fixed_conjugacy {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (e : α ≃ β) (f : α → α) (g : β → β) (h : Function.Semiconj e f g) :
    Fintype.card { x // f x = x } = Fintype.card { y // g y = y } :=
  Fintype.card_congr (e.subtypeEquiv fun x ↦ by
    change f x = x ↔ g (e x) = e x
    rw [← h x, e.injective.eq_iff])

private theorem odd_edge_card {n : ℕ} (hn : n % 2 = 1) :
    Fintype.card { x // annularHalfTurn n (annularReflVertex n x) = x } =
      2 * Fintype.card { p // ClosedMeander.actReflOddEdge n p = p } := by
  let d := (n - 1) / 2
  have ha (x : AnnularMeander n) :=
    annular_ext (x := rotateAnnular n d (annularHalfTurn n (annularReflVertex n x)))
      (y := annularEdge (rotateAnnular n d x))
      (odd_to_edge hn (topMark x)) (odd_to_edge hn (botMark x))
  have hc (p : ClosedMeander n) :
      ClosedMeander.actRot n d (ClosedMeander.actReflOddEdge n p) =
        ClosedMeander.actReflEdge n (ClosedMeander.actRot n d p) := by
    let F (P : NCMatching n) : MarkedPage n := ⟨P, faceOfGap P ⟨0, by omega⟩⟩
    exact Subtype.ext (Prod.ext (congrArg Sigma.fst (odd_to_edge hn (F p.1.1)))
      (congrArg Sigma.fst (odd_to_edge hn (F p.1.2))))
  rw [fixed_conjugacy (rotateAnnularEquiv n d) _ annularEdge ha, edge_card hn,
    fixed_conjugacy (ClosedMeander.actRot n d) _ _ hc]

private theorem annularMeanderCount_z2_cube_burnside (t : ℕ) (ht : 3 ≤ t) (ho : t % 2 = 1) :
    annularMeanderCount t + (t + 1) *
      (Fintype.card { pq : ClosedMeander t // ClosedMeander.actHalfTurn t (pageSwap t pq) = pq } +
       Fintype.card { pq : ClosedMeander t //
         ClosedMeander.actReflVertex t (pageSwap t pq) = pq }) +
      2 * Fintype.card { pq : ClosedMeander t // ClosedMeander.actReflOddEdge t pq = pq } ≡
        0 [MOD 8] := by
  let : NeZero t := ⟨by omega⟩
  let H := annularHalfTurn t
  let V := annularReflVertex t
  let S := annularPageSwap t
  have hi : Function.Involutive H := fun x ↦
    annular_ext (half_twice (topMark x)) (half_twice (botMark x))
  have vi : Function.Involutive V := fun x ↦
    annular_ext (vertex_twice (topMark x)) (vertex_twice (botMark x))
  have hv : Function.Commute H V := fun x ↦
    annular_ext (half_vertex_commute (topMark x)) (half_vertex_commute (botMark x))
  have burn := card_mod_eight_of_z2_cube H V S hi vi (fun _ ↦ rfl) hv (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hflip (x : MarkedPage t) : x.2.color ≠ ((halfMotion t).mark x).2.color := by
    change x.2.color ≠ (faceActHalfTurn _ _).color
    rw [faceActHalfTurn_color, ho]
    cases x.2.color <;> decide
  have vflip (x : MarkedPage t) : x.2.color ≠ ((vertexMotion t).mark x).2.color := by
    change x.2.color ≠ (faceActReflVertex _ _).color
    rw [faceActReflVertex_color]
    cases x.2.color <;> decide
  have h0 := emptyCard H (fun x h ↦ hflip (topMark x)
    (mark_color_congr (congrArg topMark h)).symm)
  have v0 := emptyCard V (fun x h ↦ ClosedMeander.actReflVertex_no_fixed (by omega : 2 ≤ t)
    x.1.1 (congrArg (fun z : AnnularMeander t ↦ z.1.1) h))
  have s0 := emptyCard S (fun x h ↦ pageSwap_no_fixed (by omega : 2 ≤ t)
    x.1.1 (congrArg (fun z : AnnularMeander t ↦ z.1.1) h))
  have hvs0 := emptyCard (fun x ↦ H (V (S x))) (fun x h ↦ by
    have hc := mark_color_congr (congrArg topMark h)
    change (faceActReflOddEdge _ x.1.2.2).color = x.1.2.1.color at hc
    rw [faceActReflOddEdge_color, ho] at hc
    exact x.2 (by simpa using hc.symm))
  have hs := twisted_card (by omega : 1 ≤ t) (halfMotion t) (fun x ↦ H (S x))
    (fun p ↦ ClosedMeander.actHalfTurn t (pageSwap t p)) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) half_twice hflip
  have vs := twisted_card (by omega : 1 ≤ t) (vertexMotion t) (fun x ↦ V (S x))
    (fun p ↦ ClosedMeander.actReflVertex t (pageSwap t p)) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) vertex_twice vflip
  rw [h0, v0, s0, odd_edge_card ho, hs, vs, hvs0] at burn
  simpa [annularMeanderCount, show t ≠ 0 by omega, mul_add, add_comm, add_left_comm, add_assoc]
    using burn


/-- Helper: `isPowTwo (2 * n) = isPowTwo n` for `n ≥ 1`. -/
private theorem isPowTwo_two_mul_uc {n : ℕ} (_hn : 1 ≤ n) : isPowTwo (2 * n) = isPowTwo n := by
  apply Bool.eq_iff_iff.mpr
  simp only [isPowTwo_iff]
  constructor
  · rintro ⟨a, ha⟩
    cases a with
    | zero => simp at ha
    | succ a => exact ⟨a, by rw [pow_succ'] at ha; omega⟩
  · rintro ⟨a, ha⟩
    exact ⟨a + 1, by rw [pow_succ', ha]⟩

/-- Closed meanders of order `n ≥ 2` have even cardinality (`2 ∣ Closed(n)`). -/
theorem closedMeanderCount_even (n : ℕ) (hn : 2 ≤ n) : closedMeanderCount n % 2 = 0 := by
  rw [closedMeanderCount_eq_twice_unordered n hn]
  omega

/-- For `n ≥ 2`, `closedMeanderCount n = 2 * unorderedClosedMeanderCount n`. -/
theorem closedMeanderCount_eq_two_mul_unorderedClosedMeanderCount (n : ℕ) (hn : 2 ≤ n) :
    closedMeanderCount n = 2 * unorderedClosedMeanderCount n := by
  simpa [unorderedClosedMeanderCount, show n ≠ 0 by omega] using
    closedMeanderCount_eq_twice_unordered n hn

/-- Helper: `closedMod4Formula t = 2 * (mersenneOddPart ((t - 1) / 4)).toNat` for
`t ≡ 1 [MOD 4]` with `t ≥ 5`. -/
theorem closedMod4Formula_one_mod_four (t : ℕ) (ht5 : 5 ≤ t) (ht1 : t % 4 = 1) :
    closedMod4Formula t = 2 * (mersenneOddPart ((t - 1) / 4)).toNat := by
  set k := (t - 1) / 4
  have hk1 : 1 ≤ k := by omega
  have ht_ne1 : t ≠ 1 := by omega
  have ht_odd : t % 2 ≠ 0 := by omega
  have hpar : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hpar with he | ho
  · have hmod : t / 2 % 4 = 0 := by omega
    have h8 : t / 8 = k / 2 := by omega
    have hk_eq : k = 2 * (k / 2) := by omega
    unfold closedMod4Formula
    simp only [ht_ne1, ↓reduceIte, ht_odd, hmod, Nat.reduceLT, h8]
    rw [← mersenneOddPart_two_mul (k / 2), ← hk_eq]
  · have hmod : t / 2 % 4 = 2 := by omega
    have h8 : t / 8 + 1 = (k + 1) / 2 := by omega
    have hk_eq : 2 * ((k + 1) / 2) - 1 = k := by omega
    unfold closedMod4Formula
    simp only [ht_ne1, ↓reduceIte, ht_odd, hmod, Nat.reduceLT, h8]
    rw [← mersenneOddPart_two_mul_sub_one (j := (k + 1) / 2) (by omega), hk_eq]

private theorem annularMeanderCount_odd_mod_eight (t : ℕ) (ht : t % 2 = 1) :
    annularMeanderCount t ≡
      (if t % 4 = 1 then 2 * closedMeanderCount t else 4 * (isPowTwo (t + 1)).toNat) [MOD 8] := by
  by_cases ht1 : t = 1
  · subst ht1
    rw [annularMeanderCount_one, closedMeanderCount_one]
    decide
  have ht3 : 3 ≤ t := by omega
  obtain ⟨m, rfl⟩ : ∃ m, t = 2 * m + 1 := ⟨t / 2, by omega⟩
  have hm : 1 ≤ m := by omega
  have hburn := annularMeanderCount_z2_cube_burnside (2 * m + 1) ht3 ht
  have hV_card : Fintype.card { pq : ClosedMeander (2 * m + 1) //
      ClosedMeander.actReflVertex (2 * m + 1) (pageSwap (2 * m + 1) pq) = pq } =
      vertexReflCount (2 * m + 1) :=
    Fintype.card_congr (vertexReflFixedEquiv (2 * m + 1) (by omega))
  rw [hV_card] at hburn
  have hV_even : vertexReflCount (2 * m + 1) % 2 = 0 := vertexReflCount_even (2 * m + 1) (by omega)
  have hH_even : halfTurnSwapCount (2 * m + 1) % 2 = 0 := halfTurnSwapCount_even m hm
  have hV_mod4 : closedMeanderCount (2 * m + 1) ≡ vertexReflCount (2 * m + 1) [MOD 4] :=
    closedMeanderCount_mod_four_eq_vertexReflCount (2 * m + 1) (by omega)
  have hH_mod4 : halfTurnSwapCount (2 * m + 1) ≡ closedMeanderCount (m + 1) [MOD 4] :=
    halfTurnSwapCount_odd_mod_four m hm
  have hJ_mod4 : oddEdgeReflCount (2 * m + 1) ≡ closedMeanderCount (m + 1) [MOD 4] :=
    oddEdgeReflCount_odd_mod_four m hm
  have hC_even : closedMeanderCount (2 * m + 1) % 2 = 0 :=
    closedMeanderCount_even (2 * m + 1) (by omega)
  have hCm1_even : closedMeanderCount (m + 1) % 2 = 0 :=
    closedMeanderCount_even (m + 1) (by omega)
  change annularMeanderCount (2 * m + 1) +
    (2 * m + 1 + 1) * (halfTurnSwapCount (2 * m + 1) + vertexReflCount (2 * m + 1)) +
    2 * oddEdgeReflCount (2 * m + 1) ≡ 0 [MOD 8] at hburn
  by_cases hmod4 : (2 * m + 1) % 4 = 1
  · simp only [hmod4, ↓reduceIte]
    obtain ⟨q, hq⟩ : ∃ q, 2 * m + 1 + 1 = 4 * q + 2 := ⟨(2 * m + 2) / 4, by omega⟩
    obtain ⟨s, hs⟩ : ∃ s, halfTurnSwapCount (2 * m + 1) + vertexReflCount (2 * m + 1) = 2 * s :=
      ⟨(halfTurnSwapCount (2 * m + 1) + vertexReflCount (2 * m + 1)) / 2, by omega⟩
    have hprod : (2 * m + 1 + 1) * (halfTurnSwapCount (2 * m + 1) + vertexReflCount (2 * m + 1)) =
        8 * (q * s) + 2 * (halfTurnSwapCount (2 * m + 1) + vertexReflCount (2 * m + 1)) := by
      rw [hq, hs]; ring
    rw [hprod] at hburn
    rw [Nat.ModEq] at hburn hV_mod4 hH_mod4 hJ_mod4 ⊢
    omega
  · simp only [hmod4, ↓reduceIte]
    obtain ⟨q, hq⟩ : ∃ q, 2 * m + 1 + 1 = 4 * q := ⟨(2 * m + 2) / 4, by omega⟩
    obtain ⟨s, hs⟩ : ∃ s, halfTurnSwapCount (2 * m + 1) + vertexReflCount (2 * m + 1) = 2 * s :=
      ⟨(halfTurnSwapCount (2 * m + 1) + vertexReflCount (2 * m + 1)) / 2, by omega⟩
    have hprod : (2 * m + 1 + 1) * (halfTurnSwapCount (2 * m + 1) + vertexReflCount (2 * m + 1)) =
        8 * (q * s) := by
      rw [hq, hs]; ring
    rw [hprod] at hburn
    obtain ⟨k, hk⟩ : ∃ k, m + 1 = 2 * k := ⟨(m + 1) / 2, by omega⟩
    have hk1 : 1 ≤ k := by omega
    have hCeven := closedMeanderCount_even_mod_four k hk1
    rw [← hk] at hCeven
    have hpow : isPowTwo (2 * m + 1 + 1) = isPowTwo (m + 1) := by
      have h2 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
      rw [h2, isPowTwo_two_mul_uc (by omega)]
    rw [hpow]
    rw [Nat.ModEq] at hburn hH_mod4 hJ_mod4 hCeven ⊢
    cases h : isPowTwo (m + 1) <;> simp [h] at hCeven ⊢ <;> omega

/-- **Unordered Closed Meanders Modulo 4.**
For every `a ≥ 1` and odd `t ≥ 1`, the count `U(2^a * t) = Closed(2^a * t) / 2` satisfies:
- `t = 1`: `U(2^a) ≡ 1 [MOD 4]`;
- `t ≡ 1 [MOD 4], t ≥ 5`: `U(2^a * t) ≡ Closed(t) ≡ 2 * D((t-1)/4) [MOD 4]`;
- `t ≡ 3 [MOD 4]`: `U(2^a * t) ≡ 2 * P(t + 1) [MOD 4]`. -/
theorem unorderedClosedMeanderCount_pow_two_mul_mod_four (a t : ℕ) (ha : 1 ≤ a) (ht : t % 2 = 1) :
    unorderedClosedMeanderCount (2 ^ a * t) ≡
      (if t = 1 then 1
       else if t % 4 = 1 then 2 * (mersenneOddPart ((t - 1) / 4)).toNat
       else 2 * (isPowTwo (t + 1)).toNat) [MOD 4] := by
  have hpow : 2 ≤ 2 ^ a * t := by
    have h2 : 2 ≤ 2 ^ a := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha
    have ht1 : 1 ≤ t := by omega
    simpa using Nat.mul_le_mul h2 ht1
  have h1 := closedMeanderCount_pow_two_mul_mod_eight a t ha ht
  have h2 := annularMeanderCount_odd_mod_eight t ht
  have h12 := h1.trans h2
  rw [closedMeanderCount_eq_two_mul_unorderedClosedMeanderCount _ hpow] at h12
  by_cases ht1 : t = 1
  · subst ht1
    simp only [↓reduceIte, Nat.one_mod, closedMeanderCount_one] at h12 ⊢
    rw [Nat.ModEq] at h12 ⊢
    omega
  · simp only [ht1, ↓reduceIte]
    by_cases hm1 : t % 4 = 1
    · simp only [hm1, ↓reduceIte] at h12 ⊢
      have hc := closedMeanderCount_mod_four t
      rw [closedMod4Formula_one_mod_four t (by omega) hm1] at hc
      rw [Nat.ModEq] at h12 hc ⊢
      omega
    · simp only [hm1, ↓reduceIte] at h12 ⊢
      rw [Nat.ModEq] at h12 ⊢
      omega

/-- Exact modulo-4 evaluation of the rotational quotient term `((h + 1) * Closed(h)) / 2`
for every positive `h ≥ 1`. -/
theorem half_succ_mul_closedMeanderCount_mod_four (h : ℕ) (hh : 1 ≤ h) :
    ((h + 1) * closedMeanderCount h) / 2 ≡
      (if h = 1 then 1
       else if h % 2 = 1 then ((h + 1) / 2) * closedMod4Formula h
       else
         let t := oddPart h
         if t = 1 then (h + 1) % 4
         else if t % 4 = 1 then 2 * (mersenneOddPart (t / 4)).toNat
         else 2 * (isPowTwo (t + 1)).toNat) [MOD 4] := by
  by_cases h1 : h = 1
  · subst h1
    rw [closedMeanderCount_one]
    decide
  simp only [h1, ↓reduceIte]
  by_cases hodd : h % 2 = 1
  · simp only [hodd, ↓reduceIte]
    have hdiv : ((h + 1) * closedMeanderCount h) / 2 = ((h + 1) / 2) * closedMeanderCount h := by
      have h2 : h + 1 = 2 * ((h + 1) / 2) := by omega
      conv_lhs => rw [h2, mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    rw [hdiv]
    exact (closedMeanderCount_mod_four h).mul_left _
  · simp only [hodd, ↓reduceIte]
    have hh2 : 2 ≤ h := by omega
    have hdiv : ((h + 1) * closedMeanderCount h) / 2 = (h + 1) * unorderedClosedMeanderCount h := by
      rw [closedMeanderCount_eq_two_mul_unorderedClosedMeanderCount h hh2,
        ← mul_assoc, mul_comm (h + 1) 2, mul_assoc,
        Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    rw [hdiv]
    have hh0 : h ≠ 0 := by omega
    obtain ⟨a, ha_eq⟩ := eq_pow_two_mul_oddPart hh0
    set t := oddPart h
    have ht_odd : t % 2 = 1 := oddPart_odd hh0
    have ha1 : 1 ≤ a := by
      cases a with
      | zero => simp at ha_eq; omega
      | succ a => omega
    have hu := unorderedClosedMeanderCount_pow_two_mul_mod_four a t ha1 ht_odd
    rw [← ha_eq] at hu
    by_cases ht1 : t = 1
    · simp only [ht1, ↓reduceIte] at hu ⊢
      have hm := hu.mul_left (h + 1)
      rw [mul_one] at hm
      exact hm.trans (Nat.mod_modEq (h + 1) 4).symm
    · simp only [ht1, ↓reduceIte] at hu ⊢
      by_cases hm1 : t % 4 = 1
      · simp only [hm1, ↓reduceIte] at hu ⊢
        have hq : (t - 1) / 4 = t / 4 := by omega
        rw [hq] at hu
        have hm := hu.mul_left (h + 1)
        rw [Nat.ModEq] at hm ⊢
        have hpar : (h + 1) % 2 = 1 := by omega
        cases hb : mersenneOddPart (t / 4) <;> simp [hb] at hm ⊢ <;> omega
      · simp only [hm1, ↓reduceIte] at hu ⊢
        have hm := hu.mul_left (h + 1)
        rw [Nat.ModEq] at hm ⊢
        have hpar : (h + 1) % 2 = 1 := by omega
        cases hb : isPowTwo (t + 1) <;> simp [hb] at hm ⊢ <;> omega

end ModuloFourMeanders
