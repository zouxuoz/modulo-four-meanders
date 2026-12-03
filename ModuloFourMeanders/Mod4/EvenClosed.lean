import ModuloFourMeanders.Core.Symmetry

/-! # Vertex-reflection fixed points of closed meanders -/

namespace ModuloFourMeanders

/-- Matchings forming a connected path with the vertex reflection. -/
def VertexReflMeander (n : ℕ) :=
  { P : NCMatching n // IsOverlayConnected P (reflVertexPerm n) }
  deriving Fintype, DecidableEq

/-- Number of vertex-reflection paths. -/
def vertexReflCount (n : ℕ) := Fintype.card (VertexReflMeander n)

/-- A walk along the two partner maps. -/
abbrev OverlayPath {α : Type*} (f g : α → α) :=
  Relation.ReflTransGen fun a b ↦ b = f a ∨ b = g a

theorem OverlayPath.reverse {α : Type*} {f g : α → α} (hf : Function.Involutive f)
    (hg : Function.Involutive g) {a b : α} (h : OverlayPath f g a b) : OverlayPath f g b a := by
  induction h with
  | refl => exact .refl
  | tail _ step ih =>
    apply Relation.ReflTransGen.head _ ih
    rcases step with rfl | rfl
    · exact .inl (hf _).symm
    · exact .inr (hg _).symm

/-- Unfolding a reflected path from a fixed site gives a connected two-page overlay. -/
theorem overlay_reflected_iff_of_fixed {α : Type*} (p s : α → α)
    (hp : Function.Involutive p) (hs : Function.Involutive s) (z : α) (hz : s z = z) :
    IsOverlayConnected p (s ∘ p ∘ s) ↔ IsOverlayConnected p s := by
  constructor
  · intro h x y
    induction h x y with
    | refl => exact .refl
    | tail _ step ih =>
      rcases step with rfl | rfl
      · exact ih.tail (.inl rfl)
      · exact ((ih.tail (.inr rfl)).tail (.inl rfl)).tail (.inr rfl)
  · intro h
    let q := s ∘ p ∘ s
    have hq : Function.Involutive q := fun i ↦ by simp [q, hs _, hp _]
    have all (x : α) : OverlayPath p q z x ∧ OverlayPath p q z (s x) := by
      induction h z x with
      | refl => exact ⟨.refl, by rw [hz]⟩
      | @tail x y _ step ih =>
        rcases step with rfl | rfl
        · exact ⟨ih.1.tail (.inl rfl), ih.2.tail (.inr (by simp [q, hs _]))⟩
        · exact ⟨ih.2, by simpa only [hs x] using ih.1⟩
    exact fun x y ↦ (OverlayPath.reverse hp hq (all x).1).trans (all y).1

private theorem vertex_inv (n : ℕ) : Function.Involutive (reflVertexPerm n) :=
  (reflVertexPerm n).left_inv

private theorem vertexAct_inv (n : ℕ) : Function.Involutive (actReflVertex n) :=
  (actReflVertex n).left_inv

private theorem vertexClosed_inv (n : ℕ) : Function.Involutive (ClosedMeander.actReflVertex n) :=
  fun x ↦ Subtype.ext (Prod.ext (vertexAct_inv n x.1.1) (vertexAct_inv n x.1.2))

/-- Read the first page of a closed meander fixed by vertex reflection and page swap. -/
def vertexReflFixedEquiv (n : ℕ) (hn : 1 ≤ n) :
    { x : ClosedMeander n // ClosedMeander.actReflVertex n (pageSwap n x) = x } ≃
      VertexReflMeander n := by
  have conn (P : NCMatching n) : IsOverlayConnected P (actReflVertex n P) ↔
      IsOverlayConnected P (reflVertexPerm n) :=
    overlay_reflected_iff_of_fixed P _ P.involutive (vertex_inv n) ⟨0, by omega⟩ rfl
  let second (x : { x : ClosedMeander n //
      ClosedMeander.actReflVertex n (pageSwap n x) = x }) :
      actReflVertex n x.1.1.1 = x.1.1.2 := congrArg (fun y : ClosedMeander n ↦ y.1.2) x.2
  exact
    { toFun := fun x ↦ ⟨x.1.1.1, (conn _).mp ((second x).symm ▸ x.1.2)⟩
      invFun := fun P ↦ ⟨⟨(_, _), (conn P.1).mpr P.2⟩,
        Subtype.ext (Prod.ext (vertexAct_inv n P.1) rfl)⟩
      left_inv := fun x ↦ Subtype.ext (Subtype.ext (Prod.ext rfl (second x)))
      right_inv := fun _ ↦ rfl }

theorem closedMeanderCount_one : closedMeanderCount 1 = 1 := by decide

theorem closedMeanderCount_mod_four_eq_vertexReflCount (n : ℕ) (hn : 1 ≤ n) :
    closedMeanderCount n ≡ vertexReflCount n [MOD 4] := by
  rcases eq_or_lt_of_le hn with rfl | h
  · decide
  simp only [closedMeanderCount, show n ≠ 0 by omega, ↓reduceIte]
  rw [vertexReflCount,
    ← Fintype.card_congr (vertexReflFixedEquiv n hn)]
  let v := ClosedMeander.actReflVertex n
  let t := pageSwap n
  exact card_mod_four_of_klein_four t (fun x ↦ v (t x)) (fun _ ↦ rfl)
    (vertexClosed_inv n) (fun _ ↦ rfl) (pageSwap_no_fixed h)
    (ClosedMeander.actReflVertex_no_fixed h)

theorem vertexReflCount_even (n : ℕ) (hn : 2 ≤ n) : vertexReflCount n % 2 = 0 := by
  rw [vertexReflCount, ← Fintype.card_congr (vertexReflFixedEquiv n (by omega))]
  let swap (x : { x : ClosedMeander n //
      ClosedMeander.actReflVertex n (pageSwap n x) = x }) :
      { x : ClosedMeander n // ClosedMeander.actReflVertex n (pageSwap n x) = x } :=
    ⟨pageSwap n x.1, congrArg (pageSwap n) x.2⟩
  exact card_mod_two_of_free_involution swap (fun _ ↦ rfl)
    (fun x h ↦ pageSwap_no_fixed hn x.1 (congrArg Subtype.val h))

set_option maxRecDepth 10000 in
theorem vertexReflCount_two : vertexReflCount 2 = 2 := by decide +kernel

set_option maxRecDepth 10000 in
theorem closedMeanderCount_two : closedMeanderCount 2 = 2 := by decide +kernel

private def baseSite {k : ℕ} (x : Fin (2 * (2 * k))) : Fin (2 * k) :=
  ⟨x.val % (2 * k), Nat.mod_lt _ (by have := x.isLt; omega)⟩

private theorem base_rot {k : ℕ} (j : ℕ) (x : Fin (2 * (2 * k))) :
    baseSite (rotPerm (2 * k) j x) = rotPerm k j (baseSite x) := by
  apply Fin.ext
  simp only [baseSite, rotPerm_val, Nat.mod_mod_of_dvd _ (dvd_mul_left _ _), Nat.mod_add_mod]

private theorem base_sheet {k : ℕ} (t : Fin 2) (i : Fin (2 * k)) :
    baseSite (sheetEquiv 2 k (t, i)) = i := by
  apply Fin.ext
  change (i.val + 2 * k * t.val) % (2 * k) = i.val
  simp [Nat.mod_eq_of_lt i.isLt]

private theorem base_lift {k : ℕ} (P : NCMatching k) (f : Face P) (x : Fin (2 * (2 * k))) :
    baseSite (liftMatching 2 (by decide) (by decide) P f x) = P (baseSite x) := by
  obtain ⟨g, rfl⟩ := Quotient.exists_rep f
  obtain ⟨y, rfl⟩ := (rotPerm (2 * k) g.val).surjective x
  obtain ⟨⟨t, i⟩, rfl⟩ := (sheetEquiv 2 k).surjective y
  change baseSite (actRot _ _ (tileMatching _ ((actRot _ _).symm P)) _) = _
  rw [actRot_apply, Equiv.symm_apply_apply, tileMatching_apply, base_rot, base_sheet,
    base_rot, base_sheet]
  have e := actRot_apply k g.val ((actRot k g.val).symm P) (rotPerm k g.val i)
  simpa only [Equiv.apply_symm_apply, Equiv.symm_apply_apply] using e.symm

/-- The vertex reflection fixes zero and negates every nonzero site modulo the period. -/
theorem reflVertexPerm_val (n : ℕ) (x : Fin (2 * n)) :
    (reflVertexPerm n x).val = if x.val = 0 then x.val else 2 * n - x.val := by
  change (if h : x.val = 0 then x else (⟨_, _⟩ : Fin (2 * n))).val = _
  split <;> simp_all

private theorem base_vertex {k : ℕ} (x : Fin (2 * (2 * k))) :
    baseSite (reflVertexPerm (2 * k) x) = reflVertexPerm k (baseSite x) := by
  obtain ⟨⟨t, i⟩, rfl⟩ := (sheetEquiv 2 k).surjective x
  rw [base_sheet]
  apply Fin.ext
  change _ % (2 * k) = _
  rw [reflVertexPerm_val, reflVertexPerm_val]
  change (if i.val + 2 * k * t.val = 0 then i.val + 2 * k * t.val
    else 2 * (2 * k) - (i.val + 2 * k * t.val)) %
    (2 * k) = _
  have hi := i.isLt
  fin_cases t <;> by_cases hz : i.val = 0
  all_goals simp only [Nat.mul_one, Nat.mul_zero, Nat.add_zero]
  all_goals split_ifs <;> first
    | solve | simp_all [show 2 * (2 * k) - 2 * k = 2 * k by omega]
    | skip
  all_goals first
    | omega
    | rw [show 2 * (2 * k) - i.val = (2 * k - i.val) + 2 * k by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    | rw [show 2 * (2 * k) - (i.val + 2 * k) = 2 * k - i.val by omega]
      exact Nat.mod_eq_of_lt (by omega)

theorem isOverlayConnected_cover_iff {A B : Type*} {p s : A → A} {q t : B → B}
    (hp : Function.Involutive p) (hs : Function.Involutive s)
    (hq : Function.Involutive q) (ht : Function.Involutive t)
    (π : A → B) (surj : Function.Surjective π) (mp : ∀ x, π (p x) = q (π x))
    (ms : ∀ x, π (s x) = t (π x)) (a : A)
    (fiber : ∀ y, π y = π a → OverlayPath p s a y) :
    IsOverlayConnected p s ↔ IsOverlayConnected q t := by
  constructor
  · intro h x y
    obtain ⟨u, rfl⟩ := surj x
    obtain ⟨v, rfl⟩ := surj y
    induction h u v with
    | refl => exact .refl
    | tail _ step ih =>
      rcases step with rfl | rfl
      · exact ih.tail (.inl (mp _))
      · exact ih.tail (.inr (ms _))
  · intro h
    have lift (b : B) : ∀ x, π x = b → OverlayPath p s a x := by
      induction h (π a) b with
      | refl => exact fiber
      | @tail b c _ step ih =>
        intro x hx
        rcases step with rfl | rfl
        · exact (ih (p x) (by rw [mp, hx, hq])).tail (.inl (hp x).symm)
        · exact (ih (s x) (by rw [ms, hx, ht])).tail (.inr (hs x).symm)
    exact fun x y ↦ (OverlayPath.reverse hp hs (lift _ x rfl)).trans (lift _ y rfl)

private theorem vertex_lift_iff {k : ℕ} (hk : 1 ≤ k) (P : NCMatching k) (f : Face P) :
    IsOverlayConnected (liftMatching 2 (by decide) (by decide) P f) (reflVertexPerm (2 * k)) ↔
      IsOverlayConnected P (reflVertexPerm k) := by
  let mid : Fin (2 * k) := ⟨k, by omega⟩
  let a := sheetEquiv 2 k (0, mid)
  apply isOverlayConnected_cover_iff (liftMatching 2 (by decide) (by decide) P f).involutive
    (vertex_inv _) P.involutive (vertex_inv _) baseSite
    (fun i ↦ ⟨sheetEquiv 2 k (0, i), base_sheet _ _⟩) (base_lift P f) base_vertex a
  intro y hy
  obtain ⟨⟨t, i⟩, rfl⟩ := (sheetEquiv 2 k).surjective y
  change baseSite _ = baseSite (sheetEquiv 2 k (0, mid)) at hy
  rw [base_sheet, base_sheet] at hy
  subst i
  fin_cases t
  · exact .refl
  · apply Relation.ReflTransGen.single
    right
    apply Fin.ext
    rw [reflVertexPerm_val]
    change k + 2 * k * 1 = if k + 2 * k * 0 = 0 then _ else 2 * (2 * k) - (k + 2 * k * 0)
    simp [show k ≠ 0 by omega]
    omega

theorem vertexReflCount_two_mul_fixed_eq (k : ℕ) (hk : 1 ≤ k) :
    Fintype.card { P : VertexReflMeander (2 * k) // actHalfTurn (2 * k) P.1 = P.1 } =
      (k + 1) * vertexReflCount k := by
  let fixed := { P : NCMatching (2 * k) // actHalfTurn (2 * k) P = P }
  let flip : { P : VertexReflMeander (2 * k) // actHalfTurn (2 * k) P.1 = P.1 } ≃
      { P : fixed // IsOverlayConnected P.1 (reflVertexPerm (2 * k)) } :=
    ⟨fun P ↦ ⟨⟨P.1.1, P.2⟩, P.1.2⟩, fun P ↦ ⟨⟨P.1.1, P.2⟩, P.1.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let e := rotInvariantEquiv 2 k (by decide) (by decide) hk
  let lift := e.symm.subtypeEquiv (p := fun d ↦ IsOverlayConnected d.1 (reflVertexPerm k))
    (q := fun P ↦ IsOverlayConnected P.1 (reflVertexPerm (2 * k)))
    (fun d ↦ (vertex_lift_iff hk d.1 d.2).symm)
  let pack : { d : (P : NCMatching k) × Face P // IsOverlayConnected d.1 (reflVertexPerm k) } ≃
      (P : VertexReflMeander k) × Face P.1 :=
    ⟨fun d ↦ ⟨⟨d.1.1, d.2⟩, d.1.2⟩, fun d ↦ ⟨⟨d.1.1, d.2⟩, d.1.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have count (P : NCMatching k) : Fintype.card (Face P) = k + 1 := by
    have h := Fintype.card_congr (Equiv.sumCompl (fun f : Face P ↦ f.color = false))
    simp only [Fintype.card_sum, Bool.not_eq_false] at h
    exact h.symm.trans (blackFaceCount_add_whiteFaceCount hk P)
  rw [Fintype.card_congr (flip.trans (lift.symm.trans pack)), Fintype.card_sigma]
  simp [count, vertexReflCount, Nat.mul_comm]

/-- The half-turn exchanges the two linear halves of the circle. -/
theorem halfTurnPerm_val (n : ℕ) (x : Fin (2 * n)) :
    (halfTurnPerm n x).val = if x.val < n then x.val + n else x.val - n := by
  rw [halfTurnPerm, rotPerm_val]
  split_ifs with h
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by have := x.isLt; omega)]
    omega

theorem halfTurnPerm_involutive (n : ℕ) : Function.Involutive (halfTurnPerm n) := by
  intro x
  apply Fin.ext
  simp only [halfTurnPerm_val]
  split_ifs <;> omega

theorem halfTurn_vertex_commute (n : ℕ) : Function.Commute (halfTurnPerm n) (reflVertexPerm n) := by
  intro x
  apply Fin.ext
  simp only [halfTurnPerm_val, reflVertexPerm_val]
  have := x.isLt
  split_ifs <;> omega

theorem actHalfTurn_apply (n : ℕ) (P : NCMatching n) (x : Fin (2 * n)) :
    actHalfTurn n P x = halfTurnPerm n (P (halfTurnPerm n x)) := by
  rw [actHalfTurn, actRot_apply]
  congr 2
  exact ((rotPerm n n).symm_apply_eq.mpr (halfTurnPerm_involutive n x).symm)

theorem actHalfTurn_involutive (n : ℕ) : Function.Involutive (actHalfTurn n) := by
  intro P
  apply NCMatching.ext
  funext x
  simp only [actHalfTurn_apply, halfTurnPerm_involutive n x, halfTurnPerm_involutive n (P x)]

theorem actHalfTurn_vertex_commute (n : ℕ) :
    Function.Commute (actHalfTurn n) (actReflVertex n) := by
  intro P
  apply NCMatching.ext
  funext x
  change actHalfTurn n (actReflVertex n P) x =
    reflVertexPerm n (actHalfTurn n P (reflVertexPerm n x))
  simp only [actHalfTurn_apply]
  change halfTurnPerm n (reflVertexPerm n (P (reflVertexPerm n (halfTurnPerm n x)))) = _
  rw [halfTurn_vertex_commute n, halfTurn_vertex_commute n x]

private theorem shifted_no_fixed (k : ℕ) (hk : 1 ≤ k) (P : NCMatching (2 * k)) :
    actReflVertex (2 * k) (actHalfTurn (2 * k) P) ≠ P := by
  let n := 2 * k
  let S (x : Fin (2 * n)) := reflVertexPerm n (halfTurnPerm n x)
  have fixed (x : Fin (2 * n)) : S x = x ↔ x.val = k ∨ x.val = 3 * k := by
    simp only [Fin.ext_iff, S, reflVertexPerm_val, halfTurnPerm_val, n]
    have := x.isLt
    dsimp only [n] at this
    split_ifs <;> omega
  let a : Fin (2 * n) := ⟨k, by dsimp [n]; omega⟩
  have ha : S a = a := (fixed a).mpr (.inl rfl)
  intro he
  have hp := congrArg (fun Q : NCMatching n ↦ Q a) he
  change reflVertexPerm n (actHalfTurn n P (reflVertexPerm n a)) = P a at hp
  rw [actHalfTurn_apply, halfTurn_vertex_commute n a] at hp
  change S (P (S a)) = P a at hp
  rw [ha] at hp
  have := (fixed (P a)).mp hp
  have hn := P.parity_ne a
  change (P a).val % 2 ≠ k % 2 at hn
  omega

private def vertexPathAct {n : ℕ} (e : Equiv.Perm (Fin (2 * n))) (A : Equiv.Perm (NCMatching n))
    (comm : Function.Commute e (reflVertexPerm n))
    (conj : ∀ (P : NCMatching n) i, A P i = e (P (e.symm i))) :
    Equiv.Perm (VertexReflMeander n) :=
  A.subtypeEquiv fun P ↦ by
    have h := isOverlayConnected_conj e P (reflVertexPerm n)
    have eg : e ∘ reflVertexPerm n ∘ e.symm = reflVertexPerm n :=
      funext fun i ↦ (comm (e.symm i)).trans (congrArg _ (e.apply_symm_apply i))
    rw [eg] at h
    exact (show (A P).toFun = e ∘ P ∘ e.symm from funext (conj P)) ▸ h.symm

theorem vertexReflCount_two_mul_mod_four (k : ℕ) (hk : 1 ≤ k) :
    vertexReflCount (2 * k) ≡ (k + 1) * vertexReflCount k [MOD 4] := by
  let n := 2 * k
  let s := vertexPathAct (reflVertexPerm n) (actReflVertex n) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
  let r := vertexPathAct (halfTurnPerm n) (actHalfTurn n) (halfTurn_vertex_commute n)
    (actRot_apply n n)
  have sf (P : VertexReflMeander n) : s P ≠ P := by
    intro h
    let x := (vertexReflFixedEquiv n (by dsimp [n]; omega)).symm P
    have eqP : actReflVertex n P.1 = P.1 := congrArg Subtype.val h
    apply pageSwap_no_fixed (n := n) (by dsimp [n]; omega) x
    exact Subtype.ext (Prod.ext eqP eqP.symm)
  have hc := card_mod_four_of_klein_four s r
    (fun x ↦ Subtype.ext (vertexAct_inv n x.1)) (fun x ↦ Subtype.ext (actHalfTurn_involutive n x.1))
    (fun x ↦ Subtype.ext ((actHalfTurn_vertex_commute n x.1).symm)) sf
    (fun x h ↦ shifted_no_fixed k hk x.1 (congrArg Subtype.val h))
  rw [← vertexReflCount_two_mul_fixed_eq k hk]
  exact hc.trans (congrArg (· % 4) (Fintype.card_congr
    (Equiv.subtypeEquivRight fun _ ↦ Subtype.ext_iff)))

theorem vertexReflCount_even_mod_four (m : ℕ) (hm : 1 ≤ m) :
    vertexReflCount (2 * m) ≡ (if isPowTwo (2 * m) then 2 else 0) [MOD 4] := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases base : m = 1
    · subst m
      rw [show 2 * 1 = 2 by decide, vertexReflCount_two]
      decide
    have step := vertexReflCount_two_mul_mod_four m hm
    have even := vertexReflCount_even m (by omega)
    have powers : isPowTwo (2 * m) = isPowTwo m := by
      apply Bool.eq_iff_iff.mpr
      rw [isPowTwo_iff, isPowTwo_iff]
      constructor
      · rintro ⟨a, ha⟩
        cases a with
        | zero => simp at ha
        | succ a => exact ⟨a, by rw [pow_succ] at ha; omega⟩
      · rintro ⟨a, rfl⟩
        exact ⟨a + 1, by rw [pow_succ, Nat.mul_comm]⟩
    rw [powers]
    apply step.trans
    by_cases he : m % 2 = 0
    · obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero he
      have h := ih k (by omega) (by omega)
      have u : (2 * k + 1) * vertexReflCount (2 * k) ≡ vertexReflCount (2 * k) [MOD 4] := by
        obtain ⟨v, hv⟩ := Nat.dvd_of_mod_eq_zero even
        rw [hv, Nat.add_mul, one_mul]
        have eq : 2 * k * (2 * v) = k * v * 4 := by ring
        simp [Nat.ModEq, eq, Nat.add_comm]
      exact u.trans h
    · have hp : isPowTwo m = false := by
        apply Bool.eq_false_iff.mpr
        intro ht
        obtain ⟨a, rfl⟩ := (isPowTwo_iff m).mp ht
        cases a with
        | zero => simp at base
        | succ a => simp [pow_succ] at he
      obtain ⟨u, hu⟩ : 2 ∣ m + 1 := by omega
      obtain ⟨v, hv⟩ := Nat.dvd_of_mod_eq_zero even
      rw [hu, hv, hp]
      have eq : 2 * u * (2 * v) = u * v * 4 := by ring
      simp [Nat.ModEq, eq]

theorem closedMeanderCount_even_mod_four (m : ℕ) (hm : 1 ≤ m) :
    closedMeanderCount (2 * m) ≡ (if isPowTwo (2 * m) then 2 else 0) [MOD 4] :=
  (closedMeanderCount_mod_four_eq_vertexReflCount _ (by omega)).trans
    (vertexReflCount_even_mod_four m hm)

end ModuloFourMeanders
