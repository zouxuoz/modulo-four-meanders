import ModuloFourMeanders.Core.Defs
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Algebra.BigOperators.Fin

/-! # Symmetries of matchings and boundary-gap faces -/

namespace ModuloFourMeanders

variable {n : ℕ}

private def vertexReflect {k : ℕ} (i : Fin k) : Fin k :=
  if h : i.val = 0 then i else ⟨k - i.val, by omega⟩

private theorem vertexReflect_twice {k : ℕ} : Function.Involutive (@vertexReflect k) := by
  intro i
  apply Fin.ext
  by_cases hi : i.val = 0
  · simp [vertexReflect, hi]
  · have hk : k - i.val ≠ 0 := by have := i.isLt; omega
    simp [vertexReflect, hi, hk]
    omega

/-- Reflection in the axis through site zero. -/
def reflVertexPerm (n : ℕ) : Equiv.Perm (Fin (2 * n)) :=
  ⟨vertexReflect, vertexReflect, vertexReflect_twice, vertexReflect_twice⟩

/-- Reflection in the axis between the last and first sites. -/
def reflEdgePerm (n : ℕ) : Equiv.Perm (Fin (2 * n)) := (rainbow n).toPerm

/-- Counterclockwise rotation by the given number of sites. -/
def rotPerm (n k : ℕ) : Equiv.Perm (Fin (2 * n)) := (finRotate (2 * n)) ^ k

/-- The antipodal rotation. -/
def halfTurnPerm (n : ℕ) : Equiv.Perm (Fin (2 * n)) := rotPerm n n

/-- Reflection with site coordinate sent to the residue of the half-period minus the coordinate. -/
def reflOddEdgePerm (n : ℕ) : Equiv.Perm (Fin (2 * n)) := halfTurnPerm n * reflVertexPerm n

theorem rotPerm_val (n k : ℕ) (i : Fin (2 * n)) :
    (rotPerm n k i).val = (i.val + k) % (2 * n) := by
  have := i.neZero
  induction k with
  | zero => simp [rotPerm, Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [rotPerm, pow_succ', Equiv.Perm.mul_apply, finRotate_apply]
    change (((rotPerm n k i).val + (1 : Fin (2 * n)).val) % _) = _
    change (((rotPerm n k i).val + 1 % (2 * n)) % _) = _
    rw [Nat.add_mod_mod, ih, Nat.mod_add_mod]
    congr 1

private theorem vertex_mul_edge (n : ℕ) :
    reflVertexPerm n * reflEdgePerm n = finRotate (2 * n) := by
  ext i
  change (vertexReflect (Fin.rev i)).val = _
  rw [← show rotPerm n 1 = finRotate (2 * n) by simp [rotPerm], rotPerm_val]
  simp only [vertexReflect, Fin.rev]
  split
  · rename_i h
    have he : i.val + 1 = 2 * n := by have := i.isLt; omega
    simp [he]
  · dsimp
    rw [Nat.mod_eq_of_lt (by have := i.isLt; omega)]
    omega

private theorem vertex_desc {k : ℕ} {i j : Fin k} (hi : i.val ≠ 0) (h : i < j) :
    vertexReflect j < vertexReflect i := by
  have hij : i.val < j.val := h
  have hj : j.val ≠ 0 := by omega
  simp [vertexReflect, hi, hj, Fin.lt_def]
  omega

private def reflectMatching (e : Equiv.Perm (Fin (2 * n))) (he : Function.Involutive e)
    (order : ∀ a b c d, a < b → b < c → c < d →
      (e d < e c ∧ e c < e b ∧ e b < e a) ∨ (e a < e d ∧ e d < e c ∧ e c < e b))
    (P : NCMatching n) : NCMatching n where
  toFun i := e (P (e i))
  involutive i := by dsimp; rw [he, P.involutive, he]
  no_fixed i hi := P.no_fixed (e i) ((he _).symm.trans (congrArg e hi))
  noncrossing a b c d hab hbc hcd hac hbd := by
    have h₁ : P (e a) = e c := (he _).symm.trans (congrArg e hac)
    have h₂ : P (e b) = e d := (he _).symm.trans (congrArg e hbd)
    have h₃ : P (e c) = e a := h₁ ▸ P.involutive (e a)
    have h₄ : P (e d) = e b := h₂ ▸ P.involutive (e b)
    rcases order a b c d hab hbc hcd with ⟨u, v, w⟩ | ⟨u, v, w⟩
    · exact P.noncrossing _ _ _ _ u v w h₄ h₃
    · exact P.noncrossing _ _ _ _ u v w h₁ h₄

private def reflectAction (e : Equiv.Perm (Fin (2 * n))) (he : Function.Involutive e)
    (order : ∀ a b c d, a < b → b < c → c < d →
      (e d < e c ∧ e c < e b ∧ e b < e a) ∨ (e a < e d ∧ e d < e c ∧ e c < e b)) :
    Equiv.Perm (NCMatching n) :=
  have inv : Function.Involutive (reflectMatching e he order) := by
    intro P
    apply NCMatching.ext
    funext i
    change e (e (P (e (e i)))) = P i
    rw [he, he]
  ⟨_, _, inv, inv⟩

/-- Relabel both endpoints by vertex reflection. -/
def actReflVertex (n : ℕ) : Equiv.Perm (NCMatching n) :=
  reflectAction (reflVertexPerm n) vertexReflect_twice (by
    intro a b c d hab hbc hcd
    have hb : b.val ≠ 0 := by change a.val < b.val at hab; omega
    have hc : c.val ≠ 0 := by change b.val < c.val at hbc; omega
    have hd : d.val ≠ 0 := by change c.val < d.val at hcd; omega
    by_cases ha : a.val = 0
    · right
      refine ⟨?_, vertex_desc hc hcd, vertex_desc hb hbc⟩
      change vertexReflect a < vertexReflect d
      simp [vertexReflect, ha, hd, Fin.lt_def]
    · exact .inl ⟨vertex_desc hc hcd, vertex_desc hb hbc, vertex_desc ha hab⟩)

/-- Relabel both endpoints by edge reflection. -/
def actReflEdge (n : ℕ) : Equiv.Perm (NCMatching n) :=
  reflectAction (reflEdgePerm n) Fin.rev_involutive (fun _ _ _ _ hab hbc hcd ↦
    .inl ⟨Fin.rev_lt_rev.mpr hcd, Fin.rev_lt_rev.mpr hbc, Fin.rev_lt_rev.mpr hab⟩)

/-- Relabel both endpoints by rotation. -/
def actRot (n k : ℕ) : Equiv.Perm (NCMatching n) := (actReflVertex n * actReflEdge n) ^ k

/-- Relabel both endpoints by the half-turn. -/
def actHalfTurn (n : ℕ) : Equiv.Perm (NCMatching n) := actRot n n

/-- Relabel both endpoints by the shifted reflection. -/
def actReflOddEdge (n : ℕ) : Equiv.Perm (NCMatching n) := actHalfTurn n * actReflVertex n

theorem actRot_apply (n k : ℕ) (P : NCMatching n) (i : Fin (2 * n)) :
    actRot n k P i = rotPerm n k (P ((rotPerm n k).symm i)) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [actRot, pow_succ', Equiv.Perm.mul_apply]
    change (reflVertexPerm n * reflEdgePerm n)
      (actRot n k P ((reflVertexPerm n * reflEdgePerm n).symm i)) = _
    rw [vertex_mul_edge, ih]
    simp only [rotPerm, pow_succ']
    rfl

private def closedAction (e : Equiv.Perm (Fin (2 * n))) (A : Equiv.Perm (NCMatching n))
    (hA : ∀ (P : NCMatching n) i, A P i = e (P (e.symm i))) : Equiv.Perm (ClosedMeander n) :=
  (Equiv.prodCongr A A).subtypeEquiv fun pq ↦ by
    change IsOverlayConnected pq.1 pq.2 ↔ IsOverlayConnected (A pq.1) (A pq.2)
    simpa only [IsOverlayConnected, hA, Function.comp_apply] using
      (isOverlayConnected_conj e pq.1 pq.2).symm

/-- Simultaneously rotate the two pages. -/
def ClosedMeander.actRot (n k : ℕ) : Equiv.Perm (ClosedMeander n) :=
  closedAction (rotPerm n k) (ModuloFourMeanders.actRot n k) (actRot_apply n k)

/-- Simultaneously reflect the two pages across the vertex axis. -/
def ClosedMeander.actReflVertex (n : ℕ) : Equiv.Perm (ClosedMeander n) :=
  closedAction (reflVertexPerm n) (ModuloFourMeanders.actReflVertex n) (fun _ _ ↦ rfl)

/-- Simultaneously reflect the two pages across the edge axis. -/
def ClosedMeander.actReflEdge (n : ℕ) : Equiv.Perm (ClosedMeander n) :=
  closedAction (reflEdgePerm n) (ModuloFourMeanders.actReflEdge n) (fun _ _ ↦ rfl)

/-- Simultaneously rotate the two pages by half a turn. -/
def ClosedMeander.actHalfTurn (n : ℕ) : Equiv.Perm (ClosedMeander n) := ClosedMeander.actRot n n

/-- Reflect the two pages across the shifted axis. -/
def ClosedMeander.actReflOddEdge (n : ℕ) : Equiv.Perm (ClosedMeander n) :=
  ClosedMeander.actHalfTurn n * ClosedMeander.actReflVertex n

/-- Interchange the two pages. -/
def pageSwap (n : ℕ) : Equiv.Perm (ClosedMeander n) :=
  (Equiv.prodComm _ _).subtypeEquiv fun _ ↦ ⟨IsOverlayConnected.symm, IsOverlayConnected.symm⟩

theorem pageSwap_no_fixed (hn : 2 ≤ n) (pq : ClosedMeander n) : pageSwap n pq ≠ pq := by
  intro he
  have heq : pq.1.2 = pq.1.1 := congrArg (fun x : ClosedMeander n ↦ x.1.1) he
  let i : Fin (2 * n) := ⟨0, by omega⟩
  have := pq.2.card_eq_two_of_shared pq.1.1.involutive pq.1.2.involutive
    (pq.1.1.no_fixed i).symm rfl (congrArg (fun P : NCMatching n ↦ P i) heq)
  omega

/-- Follow the chord, then advance one gap. -/
def faceStep (P : NCMatching n) : Equiv.Perm (Fin (2 * n)) := rotPerm n 1 * P.toPerm

theorem faceStep_parity (P : NCMatching n) (i : Fin (2 * n)) :
    (faceStep P i).val % 2 = i.val % 2 := by
  change (rotPerm n 1 (P i)).val % 2 = _
  rw [rotPerm_val, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 n)]
  have := P.parity_ne i
  omega

/-- A face is an orbit of boundary gaps under the chord-and-advance permutation. -/
def Face (P : NCMatching n) := Quotient (Equiv.Perm.SameCycle.setoid (faceStep P))

instance (P : NCMatching n) : DecidableEq (Face P) :=
  @Quotient.decidableEq _ _ (Equiv.Perm.instDecidableRelSameCycle (faceStep P))

instance (P : NCMatching n) : Fintype (Face P) :=
  @Quotient.fintype _ _ _ (Equiv.Perm.instDecidableRelSameCycle (faceStep P))

/-- The face incident at a boundary gap. -/
def faceOfGap (P : NCMatching n) (i : Fin (2 * n)) : Face P := Quotient.mk _ i

/-- White faces meet odd gaps and black faces meet even gaps. -/
def Face.color {P : NCMatching n} : Face P → Bool := Quotient.lift (fun i ↦ i.val % 2 == 1) (by
  intro i j hij
  obtain ⟨k, hk, rfl⟩ := Equiv.Perm.SameCycle.exists_pow_eq' hij
  clear hij hk
  induction k with
  | zero => rfl
  | succ k ih => simpa [pow_succ', Equiv.Perm.mul_apply, faceStep_parity] using ih)

/-- Number of faces incident at even gaps. -/
def blackFaceCount (P : NCMatching n) : ℕ := Fintype.card { f : Face P // f.color = false }

/-- Number of faces incident at odd gaps. -/
def whiteFaceCount (P : NCMatching n) : ℕ := Fintype.card { f : Face P // f.color = true }

private theorem vertexReflect_fixed {i : Fin (2 * n)} (hi : vertexReflect i = i) :
    i.val = 0 ∨ i.val = n := by
  by_cases h : i.val = 0
  · exact .inl h
  · have := congrArg Fin.val hi
    simp [vertexReflect, h] at this
    exact .inr (by omega)

theorem ClosedMeander.actReflVertex_no_fixed (hn : 2 ≤ n) (pq : ClosedMeander n) :
    ClosedMeander.actReflVertex n pq ≠ pq := by
  intro he
  let z : Fin (2 * n) := ⟨0, by omega⟩
  have partner (P : NCMatching n) (h : ModuloFourMeanders.actReflVertex n P = P) :
      (P z).val = n := by
    have h₁ := congrArg (fun Q : NCMatching n ↦ Q z) h
    change vertexReflect (P z) = P z at h₁
    exact (vertexReflect_fixed h₁).resolve_left (fun hz ↦ P.no_fixed z (Fin.ext hz))
  have hp := partner _ (congrArg (fun x : ClosedMeander n ↦ x.1.1) he)
  have hq := partner _ (congrArg (fun x : ClosedMeander n ↦ x.1.2) he)
  have := pq.2.card_eq_two_of_shared pq.1.1.involutive pq.1.2.involutive
    (pq.1.1.no_fixed z).symm rfl (Fin.ext (hq.trans hp.symm))
  omega

section OrbitCounts

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Cycles whose lengths divide a power of two and exceed two contribute multiples of four. -/
theorem card_mod_four_of_pow_two_perm (R : Equiv.Perm α) (a : ℕ) (hR : R ^ (2 ^ (a + 1)) = 1) :
    Fintype.card α ≡ Fintype.card { x // (R ^ 2) x = x } [MOD 4] := by
  have support_dvd (σ : Equiv.Perm α) (hs : orderOf σ ∣ 2 ^ (a + 1)) :
      4 ∣ (σ ^ 2).support.card := by
    induction σ using Equiv.Perm.cycle_induction_on with
    | base_one => simp
    | base_cycles σ hc =>
      obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hs
      by_cases h : orderOf σ ∣ 2
      · simp [orderOf_dvd_iff_pow_eq_one.mp h]
      · rw [hc.support_pow_eq_iff.mpr h, ← hc.orderOf, hk]
        have h₂ : 2 ≤ k := by
          by_contra! hlt
          rcases k with _ | k
          · simp [hk] at h
          · have : k = 0 := by omega
            simp [hk, this] at h
        exact pow_dvd_pow 2 h₂
    | induction_disjoint σ τ hd _ ihσ ihτ =>
      rw [hd.orderOf, Nat.lcm_dvd_iff] at hs
      rw [hd.commute.mul_pow, (hd.pow_disjoint_pow 2 2).card_support_mul]
      exact Nat.dvd_add (ihσ hs.1) (ihτ hs.2)
  have he := Equiv.Perm.card_fixedPoints (R ^ 2)
  rw [← Nat.card_eq_fintype_card] at he
  change Nat.card { x // (R ^ 2) x = x } = _ at he
  rw [Equiv.Perm.sum_cycleType] at he
  have hle := Finset.card_le_univ (R ^ 2).support
  have hd := support_dvd R (orderOf_dvd_of_pow_eq_one hR)
  simp only [← Nat.card_eq_fintype_card] at he hle ⊢
  rw [he]
  unfold Nat.ModEq
  omega

private def toggle (f : α → α) (i : Fin 2) (x : α) := if i = 0 then x else f x

omit [DecidableEq α] [Fintype α] in
private theorem toggle_add {f : α → α} (hf : Function.Involutive f) (i j : Fin 2) (x : α) :
    toggle f (i + j) x = toggle f i (toggle f j x) := by
  fin_cases i <;> fin_cases j <;> first | rfl | exact (hf x).symm

omit [DecidableEq α] [Fintype α] in
private theorem toggle_commute {f g : α → α} (h : Function.Commute f g) (i j : Fin 2) :
    Function.Commute (toggle f i) (toggle g j) := by
  intro x
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [toggle, hi, hj, h.eq]

/-- Burnside's congruence for three commuting involutions, including nonfaithful actions. -/
theorem card_mod_eight_of_z2_cube (f g h : α → α) (hf : Function.Involutive f)
    (hg : Function.Involutive g) (hh : Function.Involutive h)
    (hfg : Function.Commute f g) (hfh : Function.Commute f h) (hgh : Function.Commute g h) :
    Fintype.card α + Fintype.card { x // f x = x } + Fintype.card { x // g x = x } +
      Fintype.card { x // h x = x } + Fintype.card { x // f (g x) = x } +
      Fintype.card { x // f (h x) = x } + Fintype.card { x // g (h x) = x } +
      Fintype.card { x // f (g (h x)) = x } ≡ 0 [MOD 8] := by
  classical
  let G := Fin 2 × Fin 2 × Fin 2
  let act (u : G) (x : α) := toggle f u.1 (toggle g u.2.1 (toggle h u.2.2 x))
  let : AddAction G α :=
    { vadd := act
      zero_vadd := fun _ ↦ rfl
      add_vadd := by
        rintro ⟨i, j, k⟩ ⟨l, m, n⟩ x
        change toggle f (i + l) (toggle g (j + m) (toggle h (k + n) x)) = _
        rw [toggle_add hf, toggle_add hg, toggle_add hh, (toggle_commute hfg l j).eq,
          (toggle_commute hgh m k).eq, (toggle_commute hfh l k).eq]
        rfl }
  have hb := AddAction.sum_card_fixedBy_eq_card_orbits_mul_card_addGroup G α
  let fix (u : G) := Nat.card { x // act u x = x }
  have he (u : G) : Fintype.card (AddAction.fixedBy α u) = fix u := Nat.card_eq_fintype_card.symm
  simp only [he, G, Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.card_prod,
    Fintype.card_fin] at hb
  simp [fix, act, toggle] at hb
  simp only [← Nat.card_eq_fintype_card] at hb ⊢
  unfold Nat.ModEq
  omega

private theorem empty_fixed_card {f : α → α} (hf : ∀ x, f x ≠ x) :
    Fintype.card { x // f x = x } = 0 :=
  Fintype.card_eq_zero_iff.mpr ⟨fun x ↦ hf x.1 x.2⟩

/-- Orbit congruence for a commuting pair with a free first involution. -/
theorem card_mod_four_of_commuting_involutions (f g : α → α)
    (hf : Function.Involutive f) (hg : Function.Involutive g) (hc : Function.Commute f g)
    (hfree : ∀ x, f x ≠ x) :
    Fintype.card α ≡ Fintype.card { x // g x = x } +
      Fintype.card { x // f (g x) = x } [MOD 4] := by
  have h := card_mod_eight_of_z2_cube f g id hf hg (fun _ ↦ rfl) hc
    (fun _ ↦ rfl) (fun _ ↦ rfl)
  have he := card_mod_two_of_free_involution f hf hfree
  simp only [id_eq, empty_fixed_card hfree, add_zero,
    ← Nat.card_eq_fintype_card] at h he ⊢
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ : α ↦ True.intro))] at h
  unfold Nat.ModEq at *
  omega

/-- Only the second fixed set survives when the product is also free. -/
theorem card_mod_four_of_klein_four (f g : α → α)
    (hf : Function.Involutive f) (hg : Function.Involutive g) (hc : Function.Commute f g)
    (hfree : ∀ x, f x ≠ x) (hfg : ∀ x, f (g x) ≠ x) :
    Fintype.card α ≡ Fintype.card { x // g x = x } [MOD 4] := by
  simpa only [empty_fixed_card (f := fun x ↦ f (g x)) hfg, add_zero] using
    card_mod_four_of_commuting_involutions f g hf hg hc hfree

/-- An involution preserves cardinality modulo two against its fixed set. -/
theorem card_mod_two_of_involution (f : α → α) (hf : Function.Involutive f) :
    Fintype.card α ≡ Fintype.card { x // f x = x } [MOD 2] := by
  let β := { x // f x ≠ x }
  let g : β → β := fun x ↦ ⟨f x.1, fun h ↦ x.2 (by rw [hf x.1] at h; exact h.symm)⟩
  have hg : Function.Involutive g := fun x ↦ Subtype.ext (hf x.1)
  have hfree : ∀ x : β, g x ≠ x := fun x hx ↦ x.2 (congrArg Subtype.val hx)
  have hev := card_mod_two_of_free_involution g hg hfree
  have hpart : Fintype.card { x // f x = x } + Fintype.card β = Fintype.card α := by
    have := Fintype.card_congr (Equiv.sumCompl (fun x : α ↦ f x = x))
    simpa [β, Fintype.card_sum] using this
  unfold Nat.ModEq
  omega

/-- General Klein four-group orbit congruence modulo four (allowing orbits of size 1, 2, or 4). -/
theorem card_mod_four_of_klein_four_general (u v : α → α)
    (hu : Function.Involutive u) (hv : Function.Involutive v) (huv : Function.Commute u v) :
    Fintype.card α + 2 * Fintype.card { x // u x = x ∧ v x = x } ≡
      Fintype.card { x // u x = x } + Fintype.card { x // v x = x } +
        Fintype.card { x // u (v x) = x } [MOD 4] := by
  have hburn := card_mod_eight_of_z2_cube u v id hu hv (fun _ ↦ rfl) huv
    (fun _ ↦ rfl) (fun _ ↦ rfl)
  simp only [id_eq, ← Nat.card_eq_fintype_card] at hburn
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ : α ↦ True.intro))] at hburn
  have hu_inv :
      Fintype.card { x // u x = x } ≡ Fintype.card { x // u x = x ∧ v x = x } [MOD 2] := by
    let v' : { x // u x = x } → { x // u x = x } := fun x ↦
      ⟨v x.1, by rw [huv.eq, x.2]⟩
    have hv' : Function.Involutive v' := fun x ↦ Subtype.ext (hv x.1)
    have h1 := card_mod_two_of_involution v' hv'
    let e : { y : { x // u x = x } // v' y = y } ≃ { x // u x = x ∧ v x = x } :=
      { toFun := fun y ↦ ⟨y.1.1, y.1.2, congrArg Subtype.val y.2⟩
        invFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, Subtype.ext x.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    simpa [Fintype.card_congr e] using h1
  have hv_inv :
      Fintype.card { x // v x = x } ≡ Fintype.card { x // u x = x ∧ v x = x } [MOD 2] := by
    let u' : { x // v x = x } → { x // v x = x } := fun x ↦
      ⟨u x.1, by rw [← huv.eq, x.2]⟩
    have hu' : Function.Involutive u' := fun x ↦ Subtype.ext (hu x.1)
    have h1 := card_mod_two_of_involution u' hu'
    let e : { y : { x // v x = x } // u' y = y } ≃ { x // u x = x ∧ v x = x } :=
      { toFun := fun y ↦ ⟨y.1.1, congrArg Subtype.val y.2, y.1.2⟩
        invFun := fun x ↦ ⟨⟨x.1, x.2.2⟩, Subtype.ext x.2.1⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    simpa [Fintype.card_congr e] using h1
  have huv_inv : Fintype.card { x // u (v x) = x } ≡
      Fintype.card { x // u x = x ∧ v x = x } [MOD 2] := by
    let u' : { x // u (v x) = x } → { x // u (v x) = x } := fun x ↦
      ⟨u x.1, by rw [← huv.eq, x.2]⟩
    have hu' : Function.Involutive u' := fun x ↦ Subtype.ext (hu x.1)
    have h1 := card_mod_two_of_involution u' hu'
    let e : { y : { x // u (v x) = x } // u' y = y } ≃ { x // u x = x ∧ v x = x } :=
      { toFun := fun y ↦
          have hu1 : u y.1.1 = y.1.1 := congrArg Subtype.val y.2
          have hv1 : v y.1.1 = y.1.1 := by
            have := congrArg u y.1.2
            rw [hu, hu1] at this
            exact this
          ⟨y.1.1, hu1, hv1⟩
        invFun := fun x ↦ ⟨⟨x.1, by rw [x.2.2, x.2.1]⟩, Subtype.ext x.2.1⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    simpa [Fintype.card_congr e] using h1
  simp only [Nat.card_eq_fintype_card] at hburn
  unfold Nat.ModEq at *
  omega

end OrbitCounts

private abbrev Opening (P : NCMatching n) := { a // a < P a }

private def openingGap (P : NCMatching n) (hn : 1 ≤ n) : Option (Opening P) → Fin (2 * n)
  | none => ⟨0, by omega⟩
  | some a => ⟨a.1.val + 1, lt_of_le_of_lt a.2 (P a.1).isLt⟩

private theorem arch_closed_cycle (P : NCMatching n) (a : Opening P) (g i : Fin (2 * n))
    (hg : a.1 < g ∧ g ≤ P a.1) (h : (faceStep P).SameCycle g i) : a.1 < i ∧ i ≤ P a.1 := by
  obtain ⟨k, _, rfl⟩ := h.exists_pow_eq'
  let inside (x : Fin (2 * n)) := a.1 < x ∧ x ≤ P a.1
  have stable (x) (hx : inside x) : inside (faceStep P x) := by
    have step : (faceStep P x).val = ((P x).val + 1) % (2 * n) := rotPerm_val _ _ _
    have hl : a.1.val ≤ (P x).val ∧ (P x).val < (P a.1).val := by
      rcases hx.2.lt_or_eq with ht | rfl
      · exact ⟨(P.inside hx.1 ht).1.le, (P.inside hx.1 ht).2⟩
      · rw [P.involutive a.1]
        exact ⟨le_rfl, a.2⟩
    rw [Nat.mod_eq_of_lt (by have := (P a.1).isLt; omega)] at step
    change a.1.val < (faceStep P x).val ∧ (faceStep P x).val ≤ (P a.1).val
    omega
  have hall (b : ℕ) : inside (((faceStep P) ^ b) g) := by
    induction b with
    | zero => exact hg
    | succ b ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact stable _ ih
  exact hall k

private theorem sameCycle_openingGap_le (P : NCMatching n) (hn : 1 ≤ n) (o : Option (Opening P))
    (i : Fin (2 * n)) (h : (faceStep P).SameCycle (openingGap P hn o) i) :
    openingGap P hn o ≤ i := by
  cases o with
  | none => exact Nat.zero_le _
  | some a =>
    exact (arch_closed_cycle P a _ _ ⟨Nat.lt_succ_self _, a.2⟩ h).1

private theorem openingGap_injective (P : NCMatching n) (hn : 1 ≤ n) :
    Function.Injective (openingGap P hn) := by
  rintro (_ | a) (_ | b) he
  · rfl
  · exact False.elim (Nat.zero_ne_add_one _ (congrArg Fin.val he))
  · exact False.elim (Nat.zero_ne_add_one _ (congrArg Fin.val he.symm))
  · exact congrArg some (Subtype.ext (Fin.ext (Nat.succ.inj (congrArg Fin.val he))))

private theorem openingFace_bijective (P : NCMatching n) (hn : 1 ≤ n) :
    Function.Bijective (fun o ↦ faceOfGap P (openingGap P hn o)) := by
  constructor
  · intro o t he
    have h := Quotient.exact he
    apply openingGap_injective P hn
    exact le_antisymm (sameCycle_openingGap_le P hn _ _ h)
      (sameCycle_openingGap_le P hn _ _ (Equiv.Perm.SameCycle.symm h))
  · intro F
    let s := Finset.univ.filter (fun i ↦ faceOfGap P i = F)
    have mem (i) : i ∈ s ↔ faceOfGap P i = F := by simp [s]
    obtain ⟨x, hx⟩ := Quotient.exists_rep F
    let hs : s.Nonempty := ⟨x, (mem x).2 hx⟩
    let i := s.min' hs
    have hi : faceOfGap P i = F := (mem i).1 (s.min'_mem hs)
    by_cases hz : i.val = 0
    · exact ⟨none, (congrArg (faceOfGap P) (Fin.ext hz.symm)).trans hi⟩
    let a : Fin (2 * n) := ⟨i.val - 1, by have := i.isLt; omega⟩
    have ha : a.val + 1 = i.val := by dsimp [a]; omega
    have hopen : a < P a := by
      by_contra! hc
      have ht : faceStep P (P a) = i := by
        apply Fin.ext
        change (rotPerm n 1 (P (P a))).val = _
        rw [P.involutive a, rotPerm_val, ha, Nat.mod_eq_of_lt i.isLt]
      have hsame : faceOfGap P (P a) = faceOfGap P i :=
        Quotient.sound (show (faceStep P).SameCycle (P a) i from ⟨(1 : ℤ), by simpa using ht⟩)
      have hmin := s.min'_le (P a) ((mem _).2 (hsame.trans hi))
      change i.val ≤ (P a).val at hmin
      change (P a).val ≤ a.val at hc
      omega
    exact ⟨some ⟨a, hopen⟩, (congrArg (faceOfGap P) (Fin.ext ha)).trans hi⟩

/-- The exterior face and the interior face at each left endpoint exhaust the faces. -/
noncomputable def openingFaceEquiv (P : NCMatching n) (hn : 1 ≤ n) :
    Option { a // a < P a } ≃ Face P :=
  Equiv.ofBijective _ (openingFace_bijective P hn)

private theorem card_opening (P : NCMatching n) : Fintype.card (Opening P) = n := by
  let e : Opening P ≃ { x // ¬ x < P x } :=
    { toFun a := ⟨P a, by rw [P.involutive a.1]; exact a.2.le.not_gt⟩
      invFun a := ⟨P a, by
        rw [P.involutive a.1]
        exact lt_of_le_of_ne (not_lt.mp a.2) (P.no_fixed a)⟩
      left_inv a := Subtype.ext (P.involutive a)
      right_inv a := Subtype.ext (P.involutive a) }
  have he := Fintype.card_congr e
  rw [Fintype.card_subtype_compl, Fintype.card_fin] at he
  have hle := Fintype.card_subtype_le (fun a ↦ a < P a)
  rw [Fintype.card_fin] at hle
  change Fintype.card (Opening P) = 2 * n - Fintype.card (Opening P) at he
  omega

private theorem color_partition (P : NCMatching n) :
    blackFaceCount P + whiteFaceCount P = Fintype.card (Face P) := by
  let e := Equiv.subtypeEquivRight (fun f : Face P ↦ show f.color = true ↔ ¬ f.color = false by
    cases f.color <;> decide)
  unfold blackFaceCount whiteFaceCount
  rw [Fintype.card_congr e, Fintype.card_subtype_compl]
  have := Fintype.card_subtype_le (fun f : Face P ↦ f.color = false)
  omega

theorem blackFaceCount_add_whiteFaceCount (hn : 1 ≤ n) (P : NCMatching n) :
    blackFaceCount P + whiteFaceCount P = n + 1 := by
  rw [color_partition, ← Fintype.card_congr (openingFaceEquiv P hn), Fintype.card_option]
  exact congrArg (· + 1) (card_opening P)

/-- The gaps numbered from zero through the midpoint label the rainbow faces. -/
noncomputable def rainbowFaceEquiv (hn : 1 ≤ n) : Fin (n + 1) ≃ Face (rainbow n) :=
  let e : Fin (n + 1) ≃ Option (Opening (rainbow n)) :=
    { toFun i := if hi : i.val = 0 then none else some ⟨⟨i.val - 1, by omega⟩, by
        change i.val - 1 < 2 * n - (i.val - 1 + 1)
        omega⟩
      invFun o := match o with
        | none => ⟨0, by omega⟩
        | some a => ⟨a.1.val + 1, by
            have ha := a.2
            change a.1.val < 2 * n - (a.1.val + 1) at ha
            omega⟩
      left_inv i := by
        by_cases hi : i.val = 0 <;> simp [hi, Fin.ext_iff]; omega
      right_inv o := by
        cases o with
        | none => rfl
        | some a => simp }
  e.trans (openingFaceEquiv (rainbow n) hn)

private theorem rainbowFace_color (hn : 1 ≤ n) (i : Fin (n + 1)) :
    ((rainbowFaceEquiv hn) i).color = (i.val % 2 == 1) := by
  change ((openingGap (rainbow n) hn (if h : i.val = 0 then none else some _)).val % 2 == 1) = _
  split
  · rename_i h
    simp [openingGap, h]
  · change ((i.val - 1 + 1) % 2 == 1) = _
    congr 2
    omega

theorem blackFaceCount_rainbow (hn : 1 ≤ n) : blackFaceCount (rainbow n) = n / 2 + 1 := by
  let e : Fin (n / 2 + 1) ≃ { i : Fin (n + 1) // i.val % 2 = 0 } :=
    { toFun i := ⟨⟨2 * i.val, by omega⟩, by simp⟩
      invFun i := ⟨i.1.val / 2, by have := i.1.isLt; omega⟩
      left_inv i := Fin.ext (by simp)
      right_inv i := Subtype.ext (Fin.ext (by
        change 2 * (i.1.val / 2) = i.1.val
        have := i.2
        omega)) }
  let c := (rainbowFaceEquiv hn).subtypeEquiv (p := fun i ↦ i.val % 2 = 0)
    (q := fun f ↦ f.color = false) (fun i ↦ by rw [rainbowFace_color]; simp)
  exact (Fintype.card_congr (e.trans c)).symm.trans (Fintype.card_fin _)

theorem whiteFaceCount_rainbow (hn : 1 ≤ n) : whiteFaceCount (rainbow n) = (n + 1) / 2 := by
  have h := blackFaceCount_add_whiteFaceCount hn (rainbow n)
  rw [blackFaceCount_rainbow hn] at h
  omega

private def gapColor (i : Fin (2 * n)) : Bool := i.val % 2 == 1

private theorem next_color (i : Fin (2 * n)) : gapColor (rotPerm n 1 i) = !gapColor i := by
  simp only [gapColor, rotPerm_val, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 n)]
  apply Bool.eq_iff_iff.mpr
  simp
  omega

private theorem partner_color (P : NCMatching n) (i : Fin (2 * n)) :
    gapColor (P i) = !gapColor i := by
  have := P.parity_ne i
  apply Bool.eq_iff_iff.mpr
  simp [gapColor]
  omega

private abbrev ColorGap (n : ℕ) (b : Bool) := { i : Fin (2 * n) // gapColor i = b }

private def chooseGap (b : Bool) (i : Fin (2 * n)) : ColorGap n b :=
  if h : gapColor i = b then ⟨i, h⟩ else ⟨rotPerm n 1 i, by
    rw [next_color]
    revert h
    cases gapColor i <;> cases b <;> decide⟩

private def incident (P : NCMatching n) {b : Bool} (i : ColorGap n b) :
    { f : Face P // f.color = b } :=
  ⟨faceOfGap P i, i.2⟩

private theorem incident_surjective (P : NCMatching n) (b : Bool) :
    Function.Surjective (incident P (b := b)) := by
  rintro ⟨F, hF⟩
  obtain ⟨i, rfl⟩ := Quotient.exists_rep F
  exact ⟨⟨i, hF⟩, rfl⟩

private theorem incident_partner (P : NCMatching n) (b : Bool) (i : Fin (2 * n)) :
    incident P (chooseGap b (P i)) = incident P (chooseGap b i) := by
  have hstep (x : Fin (2 * n)) : faceOfGap P (faceStep P x) = faceOfGap P x :=
    (Quotient.sound (show (faceStep P).SameCycle x (faceStep P x) from ⟨1, by simp⟩)).symm
  have inv := P.involutive i
  apply Subtype.ext
  by_cases hi : gapColor i = b
  · have hpi : gapColor (P i) ≠ b := by rw [partner_color, hi]; cases b <;> decide
    suffices faceOfGap P (rotPerm n 1 (P i)) = faceOfGap P i by
      simpa [chooseGap, hi, hpi, incident] using this
    exact hstep i
  · have hpi : gapColor (P i) = b := by
      rw [partner_color]
      revert hi
      cases gapColor i <;> cases b <;> decide
    simp [chooseGap, hi, hpi, incident]
    have := (hstep (P i)).symm
    change faceOfGap P (P i) = faceOfGap P (rotPerm n 1 (P (P i))) at this
    rwa [inv] at this

private theorem card_colorGap (n : ℕ) (b : Bool) : Nat.card (ColorGap n b) = n := by
  let k := b.toNat
  have hk : k ≤ 1 := by cases b <;> decide
  let e : Fin n ≃ ColorGap n b :=
    { toFun i := ⟨⟨2 * i.val + k, by omega⟩, by cases b <;> simp [gapColor, k]⟩
      invFun i := ⟨i.1.val / 2, by have := i.1.isLt; omega⟩
      left_inv i := Fin.ext (by change (2 * i.val + k) / 2 = i.val; omega)
      right_inv i := Subtype.ext (Fin.ext (by
        change 2 * (i.1.val / 2) + k = i.1.val
        have h := i.2
        cases b <;> simp [gapColor, k] at h ⊢ <;> omega)) }
  exact (Nat.card_congr e).symm.trans (Nat.card_fin n)

-- One edge per gap joins its two incident faces. Overlay steps keep one endpoint
-- fixed, so the incidence graph is connected and has at most one more vertex than edges.
private theorem colored_face_bound (hn : 1 ≤ n) (P Q : NCMatching n) (conn : IsOverlayConnected P Q)
    (b : Bool) : Nat.card { f : Face P // f.color = b } + Nat.card { f : Face Q // f.color = b }
      ≤ n + 1 := by
  let V := { f : Face P // f.color = b } ⊕ { f : Face Q // f.color = b }
  let L (i : ColorGap n b) : V := .inl (incident P i)
  let R (i : ColorGap n b) : V := .inr (incident Q i)
  let edge (i : ColorGap n b) := Sym2.mk (L i) (R i)
  let G := SimpleGraph.fromEdgeSet (Set.range edge)
  have adj (i) : G.Adj (L i) (R i) :=
    (SimpleGraph.fromEdgeSet_adj _).mpr ⟨⟨i, rfl⟩, by simp [L, R]⟩
  let z : Fin (2 * n) := ⟨0, by omega⟩
  let root := L (chooseGap b z)
  have reach (i : Fin (2 * n)) : G.Reachable root (L (chooseGap b i)) := by
    induction conn z i with
    | refl => exact .rfl
    | @tail x _ _ step ih =>
      rcases step with rfl | rfl
      · simpa only [L, incident_partner] using ih
      · have hr := ih.trans (adj _).reachable
        have eq : R (chooseGap b (Q x)) = R (chooseGap b x) :=
          congrArg Sum.inr (incident_partner ..)
        exact hr.trans (eq ▸ (adj (chooseGap b (Q x))).symm.reachable)
  have all_left (i : ColorGap n b) : G.Reachable root (L i) := by
    simpa [chooseGap, i.2] using reach i
  have hconn : G.Connected := (SimpleGraph.connected_iff_exists_forall_reachable G).mpr ⟨root, by
    rintro (u | v)
    · obtain ⟨i, rfl⟩ := incident_surjective P b u
      exact all_left i
    · obtain ⟨i, rfl⟩ := incident_surjective Q b v
      exact (all_left i).trans (adj i).reachable⟩
  let E (i : ColorGap n b) : G.edgeSet := ⟨edge i, adj i⟩
  have onto : Function.Surjective E := by
    rintro ⟨e, he⟩
    have hr : e ∈ Set.range edge := (SimpleGraph.edgeSet_fromEdgeSet _ ▸ he).1
    obtain ⟨i, rfl⟩ := hr
    exact ⟨i, rfl⟩
  have he := Nat.card_le_card_of_surjective E onto
  rw [card_colorGap] at he
  have hv := hconn.card_vert_le_card_edgeSet_add_one
  change Nat.card (_ ⊕ _) ≤ _ at hv
  rw [Nat.card_sum] at hv
  omega

/-- In a connected overlay, black faces on one page pair in number with white faces on the other. -/
theorem blackFaceCount_snd_eq_whiteFaceCount_fst (hn : 1 ≤ n) (pq : ClosedMeander n) :
    blackFaceCount pq.1.2 = whiteFaceCount pq.1.1 := by
  have hb := colored_face_bound hn _ _ pq.2 false
  have hw := colored_face_bound hn _ _ pq.2 true
  simp only [Nat.card_eq_fintype_card] at hb hw
  have hp := blackFaceCount_add_whiteFaceCount hn pq.1.1
  have hq := blackFaceCount_add_whiteFaceCount hn pq.1.2
  unfold blackFaceCount whiteFaceCount at *
  omega

theorem whiteFaceCount_snd_eq_blackFaceCount_fst (hn : 1 ≤ n) (pq : ClosedMeander n) :
    whiteFaceCount pq.1.2 = blackFaceCount pq.1.1 :=
  (blackFaceCount_snd_eq_whiteFaceCount_fst hn (pageSwap n pq)).symm

private theorem faceStep_rot (k : ℕ) (P : NCMatching n) :
    faceStep (actRot n k P) = rotPerm n k * faceStep P * (rotPerm n k)⁻¹ := by
  have h := Commute.pow_pow_self (finRotate (2 * n)) 1 k
  change Commute (rotPerm n 1) (rotPerm n k) at h
  ext1 i
  change rotPerm n 1 ((actRot n k P) i) = rotPerm n k (rotPerm n 1 (P ((rotPerm n k).symm i)))
  rw [actRot_apply]
  exact DFunLike.congr_fun h.eq _

/-- Rotate every gap of a face. -/
def faceActRot (k : ℕ) (P : NCMatching n) : Face P ≃ Face (actRot n k P) :=
  Quotient.congr (rotPerm n k) (fun i j ↦ by
    change (faceStep P).SameCycle i j ↔ (faceStep (actRot n k P)).SameCycle _ _
    rw [faceStep_rot, Equiv.Perm.sameCycle_conj]
    simp)

@[simp] theorem faceActRot_color (k : ℕ) (P : NCMatching n) (F : Face P) :
    (faceActRot k P F).color = (F.color ^^ (k % 2 == 1)) := by
  obtain ⟨i, rfl⟩ := Quotient.exists_rep F
  change ((rotPerm n k i).val % 2 == 1) = ((i.val % 2 == 1) ^^ (k % 2 == 1))
  rw [rotPerm_val, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 n)]
  by_cases hi : i.val % 2 = 1 <;> by_cases hk : k % 2 = 1 <;>
    apply Bool.eq_iff_iff.mpr <;> simp [hi, hk] <;> omega

private theorem edge_step (P : NCMatching n) :
    faceStep (actReflEdge n P) = reflVertexPerm n * (faceStep P)⁻¹ * (reflVertexPerm n)⁻¹ := by
  have hr : rotPerm n 1 = reflVertexPerm n * reflEdgePerm n := by
    simp [rotPerm, vertex_mul_edge]
  have hE : (reflEdgePerm n)⁻¹ = reflEdgePerm n := rfl
  have hV : (reflVertexPerm n)⁻¹ = reflVertexPerm n := rfl
  have hP : P.toPerm⁻¹ = P.toPerm := rfl
  have hE₂ : reflEdgePerm n * reflEdgePerm n = 1 := by ext1 i; exact Fin.rev_rev i
  have hV₂ : reflVertexPerm n * reflVertexPerm n = 1 := by ext1 i; exact vertexReflect_twice i
  have hact : (actReflEdge n P).toPerm = reflEdgePerm n * P.toPerm * reflEdgePerm n := rfl
  rw [faceStep, faceStep, hact, hr, mul_inv_rev, mul_inv_rev, hE, hV, hP]
  simp only [mul_assoc, ← mul_assoc (reflEdgePerm n) (reflEdgePerm n), hE₂, one_mul, hV₂, mul_one]

/-- Edge reflection sends gap i to the gap with opposite coordinate. -/
def faceActReflEdge (P : NCMatching n) : Face P ≃ Face (actReflEdge n P) :=
  Quotient.congr (reflVertexPerm n) (fun i j ↦ by
    change (faceStep P).SameCycle i j ↔ (faceStep (actReflEdge n P)).SameCycle _ _
    rw [edge_step, Equiv.Perm.sameCycle_conj]
    simp)

@[simp] theorem faceActReflEdge_color (P : NCMatching n) (F : Face P) :
    (faceActReflEdge P F).color = F.color := by
  obtain ⟨i, rfl⟩ := Quotient.exists_rep F
  change ((vertexReflect i).val % 2 == 1) = (i.val % 2 == 1)
  by_cases hi : i.val = 0
  · simp [vertexReflect, hi]
  · simp only [vertexReflect, hi, ↓reduceDIte]
    congr 1
    omega

/-- Vertex reflection is edge reflection followed by a one-gap rotation. -/
def faceActReflVertex (P : NCMatching n) : Face P ≃ Face (actReflVertex n P) :=
  ((faceActReflEdge P).trans (faceActRot 1 _)).trans (Equiv.cast (congrArg Face (by
    change actReflVertex n (actReflEdge n (actReflEdge n P)) = _
    exact congrArg (actReflVertex n) ((actReflEdge n).symm_apply_apply P))))

@[simp] theorem faceActReflVertex_color (P : NCMatching n) (F : Face P) :
    (faceActReflVertex P F).color = !F.color := by
  have cast_color {P Q : NCMatching n} (h : P = Q) (F : Face P) :
      ((Equiv.cast (congrArg Face h)) F).color = F.color := by subst Q; rfl
  unfold faceActReflVertex
  rw [Equiv.trans_apply, cast_color, Equiv.trans_apply, faceActRot_color, faceActReflEdge_color]
  · simp
  · exact congrArg (actReflVertex n) ((actReflEdge n).symm_apply_apply P)

/-- The antipodal action on boundary faces. -/
def faceActHalfTurn (P : NCMatching n) : Face P ≃ Face (actHalfTurn n P) := faceActRot n P

/-- The shifted reflection on boundary faces. -/
def faceActReflOddEdge (P : NCMatching n) : Face P ≃ Face (actReflOddEdge n P) :=
  (faceActReflVertex P).trans (faceActHalfTurn _)

@[simp] theorem faceActHalfTurn_color (P : NCMatching n) (F : Face P) :
    (faceActHalfTurn P F).color = (F.color ^^ (n % 2 == 1)) := faceActRot_color n P F

@[simp] theorem faceActReflOddEdge_color (P : NCMatching n) (F : Face P) :
    (faceActReflOddEdge P F).color = ((!F.color) ^^ (n % 2 == 1)) := by
  change (faceActHalfTurn _ (faceActReflVertex P F)).color = _
  rw [faceActHalfTurn_color, faceActReflVertex_color]

section Lift

variable {q m : ℕ}

/-- Identify a site of a cyclic cover by its sheet and its base site. -/
def sheetEquiv (q m : ℕ) : Fin q × Fin (2 * m) ≃ Fin (2 * (q * m)) :=
  finProdFinEquiv.trans (finCongr (by ac_rfl))

private theorem sheet_val (t : Fin q) (i : Fin (2 * m)) :
    (sheetEquiv q m (t, i)).val = i.val + 2 * m * t.val := rfl

private theorem sheet_lt {s t : Fin q} {i j : Fin (2 * m)} :
    sheetEquiv q m (s, i) < sheetEquiv q m (t, j) ↔ s < t ∨ s = t ∧ i < j := by
  change i.val + (2 * m) * s.val < j.val + (2 * m) * t.val ↔ _
  have mono {u v : Fin q} (h : u < v) : 2 * m * u.val + 2 * m ≤ 2 * m * v.val := by
    simpa [Nat.mul_succ] using Nat.mul_le_mul_left (2 * m) (show u.val + 1 ≤ v.val from h)
  rcases lt_trichotomy s t with h | rfl | h
  · have := mono h
    simp [h, show i.val + 2 * m * s.val < j.val + 2 * m * t.val by have := i.isLt; omega]
  · simp only [lt_self_iff_false, true_and, false_or, Nat.add_lt_add_iff_right]
    rfl
  · have := mono h
    simp [h.not_gt, h.ne', show ¬ i.val + 2 * m * s.val < j.val + 2 * m * t.val by
      have := j.isLt; omega]

/-- Put the same linear chord diagram on every consecutive sheet. -/
def tileMatching (q : ℕ) (P : NCMatching m) : NCMatching (q * m) where
  toFun x := let ti := (sheetEquiv q m).symm x; sheetEquiv q m (ti.1, P ti.2)
  involutive x := by
    obtain ⟨⟨t, i⟩, rfl⟩ := (sheetEquiv q m).surjective x
    simp [P.involutive i]
  no_fixed x := by
    obtain ⟨⟨t, i⟩, rfl⟩ := (sheetEquiv q m).surjective x
    simp [P.no_fixed]
  noncrossing a b c d hab hbc hcd hac hbd := by
    obtain ⟨⟨s, i⟩, rfl⟩ := (sheetEquiv q m).surjective a
    obtain ⟨⟨t, j⟩, rfl⟩ := (sheetEquiv q m).surjective b
    obtain ⟨⟨u, k⟩, rfl⟩ := (sheetEquiv q m).surjective c
    obtain ⟨⟨v, l⟩, rfl⟩ := (sheetEquiv q m).surjective d
    simp only [Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq, Prod.mk.injEq] at hac hbd
    obtain ⟨rfl, rfl⟩ := hac
    obtain ⟨rfl, rfl⟩ := hbd
    rw [sheet_lt] at hab hbc hcd
    have hst : s = t := le_antisymm (hab.elim LT.lt.le (·.1.le)) (hbc.elim LT.lt.le (·.1.le))
    subst t
    simp only [lt_self_iff_false, true_and, false_or] at hab hbc hcd
    exact P.noncrossing _ _ _ _ hab hbc hcd rfl rfl

@[simp] theorem tileMatching_apply (t : Fin q) (i : Fin (2 * m)) (P : NCMatching m) :
    tileMatching q P (sheetEquiv q m (t, i)) = sheetEquiv q m (t, P i) := by
  simp [tileMatching]

private theorem rot_one_val {k : ℕ} (i : Fin k) :
    (finRotate k i).val = if i.val + 1 < k then i.val + 1 else 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero i.pos.ne'
  rw [coe_finRotate]
  split <;> rename_i h
  · subst i
    simp
  · have ht := Fin.val_lt_last h
    simp [show i.val + 1 < k + 1 by omega]

private def cutSheet (g i : Fin (2 * m)) : Equiv.Perm (Fin q) :=
  if i < g then finRotate q else 1

private theorem rotate_sheet (g i : Fin (2 * m)) (t : Fin q) :
    rotPerm (q * m) g.val (sheetEquiv q m (t, i)) =
      sheetEquiv q m (cutSheet g (rotPerm m g.val i) t, rotPerm m g.val i) := by
  apply Fin.ext
  rw [rotPerm_val, sheet_val, sheet_val]
  have hi := i.isLt
  have hg := g.isLt
  have ht := t.isLt
  have he : 2 * (q * m) = (2 * m) * q := by ac_rfl
  rw [he]
  have bound : 2 * m * t.val + 2 * m ≤ 2 * m * q := by
    simpa [Nat.mul_succ] using Nat.mul_le_mul_left (2 * m) ht
  by_cases wrap : i.val + g.val < 2 * m
  · have hv : (rotPerm m g.val i).val = i.val + g.val := by
      rw [rotPerm_val, Nat.mod_eq_of_lt wrap]
    have hge : ¬ rotPerm m g.val i < g := by change ¬ _ < g.val; rw [hv]; omega
    simp only [cutSheet, hge, ↓reduceIte, Equiv.Perm.one_apply, hv]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · have hv : (rotPerm m g.val i).val = i.val + g.val - 2 * m := by
      rw [rotPerm_val, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hlt : rotPerm m g.val i < g := by change _ < g.val; rw [hv]; omega
    simp only [cutSheet, hlt, ↓reduceIte, hv, rot_one_val]
    split
    · rename_i h
      have bound₂ := Nat.mul_le_mul_left (2 * m) h
      simp only [Nat.mul_succ] at bound₂ ⊢
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · have hq : q = t.val + 1 := by omega
      have hsize := congrArg (2 * m * ·) hq
      rw [Nat.mul_succ] at hsize
      rw [hsize, Nat.mul_zero, Nat.add_zero, Nat.mod_eq_sub_mod (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega

/-- Cut at a specified gap, tile the linear diagram, and restore the original labels. -/
def liftAtGap (q : ℕ) (P : NCMatching m) (g : Fin (2 * m)) : NCMatching (q * m) :=
  actRot (q * m) g.val (tileMatching q ((actRot m g.val).symm P))

private def cutSite (g : Fin (2 * m)) (t : Fin q) (i : Fin (2 * m)) :=
  sheetEquiv q m (cutSheet g i t, i)

private theorem cutSite_eq_rot (g i : Fin (2 * m)) (t : Fin q) :
    cutSite g t i = rotPerm (q * m) g.val (sheetEquiv q m (t, (rotPerm m g.val).symm i)) := by
  rw [rotate_sheet, Equiv.apply_symm_apply]
  rfl

private theorem liftAtGap_cutSite (P : NCMatching m) (g i : Fin (2 * m)) (t : Fin q) :
    liftAtGap q P g (cutSite g t i) = cutSite g t (P i) := by
  have h : (actRot m g.val).symm P ((rotPerm m g.val).symm i) = (rotPerm m g.val).symm (P i) := by
    apply (rotPerm m g.val).injective
    rw [← actRot_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rw [liftAtGap, cutSite_eq_rot, actRot_apply, Equiv.symm_apply_apply, tileMatching_apply, h,
    ← cutSite_eq_rot]

private theorem liftAtGap_sheet (P : NCMatching m) (g i : Fin (2 * m)) (t : Fin q) :
    liftAtGap q P g (sheetEquiv q m (t, i)) =
      sheetEquiv q m (cutSheet g (P i) ((cutSheet g i).symm t), P i) := by
  simpa only [cutSite, Equiv.apply_symm_apply] using
    liftAtGap_cutSite P g i ((cutSheet g i).symm t)

private theorem chord_cut_iff (P : NCMatching m) {g h : Fin (2 * m)}
    (he : (faceStep P).SameCycle g h) (i : Fin (2 * m)) :
    (i < g ∧ ¬ P i < g) ↔ (i < h ∧ ¬ P i < h) := by
  by_cases hi : i < P i
  · simpa only [not_lt] using
      (Iff.intro (fun hg ↦ arch_closed_cycle P ⟨i, hi⟩ _ _ hg he)
        (fun hh ↦ arch_closed_cycle P ⟨i, hi⟩ _ _ hh he.symm))
  · constructor <;> rintro ⟨hl, hr⟩ <;> exact (hr (lt_of_le_of_lt (not_lt.mp hi) hl)).elim

/-- All cuts on a common face give the same matching upstairs. -/
theorem liftAtGap_eq_of_sameCycle (q : ℕ) (P : NCMatching m) {g h : Fin (2 * m)}
    (he : (faceStep P).SameCycle g h) : liftAtGap q P g = liftAtGap q P h := by
  apply NCMatching.ext
  funext x
  obtain ⟨⟨t, i⟩, rfl⟩ := (sheetEquiv q m).surjective x
  rw [liftAtGap_sheet, liftAtGap_sheet]
  have h₁ := chord_cut_iff P he i
  have h₂ := chord_cut_iff P he (P i)
  rw [P.involutive i] at h₂
  by_cases a : i < g <;> by_cases b : P i < g <;>
    by_cases c : i < h <;> by_cases d : P i < h <;>
    simp only [cutSheet, a, b, c, d, ↓reduceIte, Equiv.apply_symm_apply] at * <;> tauto

/-- The cyclic lift of a face-marked matching, computed by cutting at any representative. -/
def liftMatching (q : ℕ) (_hq : 2 ∣ q) (_hq0 : 0 < q) (P : NCMatching m) :
    Face P → NCMatching (q * m) :=
  Quotient.lift (liftAtGap q P) (fun _ _ ↦ liftAtGap_eq_of_sameCycle q P)

@[simp] theorem liftMatching_faceOfGap (q : ℕ) (hq : 2 ∣ q) (hq0 : 0 < q)
    (P : NCMatching m) (g : Fin (2 * m)) :
    liftMatching q hq hq0 P (faceOfGap P g) = liftAtGap q P g := rfl

private theorem period_sheet (i : Fin (2 * m)) (t : Fin q) :
    rotPerm (q * m) (2 * m) (sheetEquiv q m (t, i)) = sheetEquiv q m (finRotate q t, i) := by
  apply Fin.ext
  rw [rotPerm_val, sheet_val, sheet_val, rot_one_val]
  have hi := i.isLt
  have ht := t.isLt
  have he : 2 * (q * m) = (2 * m) * q := by ac_rfl
  rw [he]
  split
  · rename_i h
    have hbound := Nat.mul_le_mul_left (2 * m) h
    simp only [Nat.mul_succ] at hbound ⊢
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · have h : q = t.val + 1 := by omega
    have he := congrArg (2 * m * ·) h
    rw [Nat.mul_succ] at he
    rw [he, Nat.mul_zero, Nat.add_zero, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

/-- Rotation by one full base period fixes any lift. -/
theorem actRot_liftMatching (q : ℕ) (hq : 2 ∣ q) (hq0 : 0 < q) (P : NCMatching m) (f : Face P) :
    actRot (q * m) (2 * m) (liftMatching q hq hq0 P f) = liftMatching q hq hq0 P f := by
  obtain ⟨g, rfl⟩ := Quotient.exists_rep f
  apply NCMatching.ext
  funext x
  obtain ⟨y, rfl⟩ := (rotPerm (q * m) (2 * m)).surjective x
  obtain ⟨⟨t, i⟩, rfl⟩ := (sheetEquiv q m).surjective y
  change actRot _ _ (liftAtGap q P g) _ = liftAtGap q P g _
  rw [actRot_apply, Equiv.symm_apply_apply, liftAtGap_sheet, period_sheet, period_sheet,
    liftAtGap_sheet]
  by_cases hi : i < g <;> by_cases hp : P i < g <;>
    simp only [cutSheet, hi, hp, ↓reduceIte, Equiv.Perm.one_apply, Equiv.apply_symm_apply,
      Equiv.symm_apply_apply]; rfl

/-- The midpoint cut of the rainbow gives the doubled rainbow. -/
theorem rainbow_two_mul_eq_lift (hm : 1 ≤ m) :
    rainbow (2 * m) = liftMatching 2 (by decide) (by decide) (rainbow m)
      (faceOfGap (rainbow m) ⟨m, by omega⟩) := by
  let g : Fin (2 * m) := ⟨m, by omega⟩
  apply NCMatching.ext
  funext x
  obtain ⟨⟨t, i⟩, rfl⟩ := (sheetEquiv 2 m).surjective x
  change Fin.rev _ = liftAtGap 2 (rainbow m) g _
  rw [liftAtGap_sheet]
  have hi := i.isLt
  apply Fin.ext
  change 2 * (2 * m) - ((sheetEquiv 2 m (t, i)).val + 1) = _
  simp only [sheet_val]
  change _ = 2 * m - (i.val + 1) + 2 * m * _
  by_cases h : i < g
  · have h' : ¬ (rainbow m) i < g := by
      change ¬ 2 * m - (i.val + 1) < m
      change i.val < m at h
      omega
    fin_cases t <;> simp only [cutSheet, h, h', ↓reduceIte, Equiv.Perm.one_apply] <;>
      first | change _ = _ + 2 * m * 1 | change _ = _ + 2 * m * 0
    all_goals simp; omega
  · have h' : (rainbow m) i < g := by
      change 2 * m - (i.val + 1) < m
      change ¬ i.val < m at h
      omega
    fin_cases t <;> simp only [cutSheet, h, h', ↓reduceIte] <;>
      first | change _ = _ + 2 * m * 1 | change _ = _ + 2 * m * 0
    all_goals simp; omega

private structure PeriodData (q m : ℕ) [NeZero q] (A : NCMatching (q * m)) where
  base : Fin (2 * m) → Fin (2 * m)
  shift : Fin (2 * m) → Fin q
  map_site (t i) : A (sheetEquiv q m (t, i)) = sheetEquiv q m (t + shift i, base i)

open Fin.NatCast in
private def periodData [NeZero q] (A : NCMatching (q * m))
    (hA : actRot (q * m) (2 * m) A = A) : PeriodData q m A := by
  let B (i : Fin (2 * m)) := (sheetEquiv q m).symm (A (sheetEquiv q m (0, i)))
  refine ⟨fun i ↦ (B i).2, fun i ↦ (B i).1, ?_⟩
  intro t i
  have hcomm (x) : A (rotPerm (q * m) (2 * m) x) = rotPerm (q * m) (2 * m) (A x) := by
    have h := actRot_apply (q * m) (2 * m) A (rotPerm (q * m) (2 * m) x)
    rwa [hA, Equiv.symm_apply_apply] at h
  have all (k : ℕ) : A (sheetEquiv q m ((k : Fin q), i)) =
      sheetEquiv q m ((k : Fin q) + (B i).1, (B i).2) := by
    induction k with
    | zero => simp [B]
    | succ k ih =>
      rw [Nat.cast_succ, ← finRotate_apply, ← period_sheet, hcomm, ih, period_sheet]
      simp [finRotate_apply, add_right_comm]
  simpa using all t.val

private theorem PeriodData.inv [NeZero q] {A : NCMatching (q * m)} (D : PeriodData q m A)
    (i : Fin (2 * m)) : D.shift i + D.shift (D.base i) = 0 ∧ D.base (D.base i) = i := by
  have h := A.involutive (sheetEquiv q m (0, i))
  change A (A _) = _ at h
  simpa only [D.map_site, zero_add, Equiv.apply_eq_iff_eq, Prod.mk.injEq] using h

private theorem PeriodData.base_ne [NeZero q] {A : NCMatching (q * m)} (D : PeriodData q m A)
    (i : Fin (2 * m)) : D.base i ≠ i := by
  have h := A.parity_ne (sheetEquiv q m (0, i))
  rw [D.map_site, sheet_val, sheet_val] at h
  rintro he
  simp [he, Nat.mul_assoc] at h

private theorem PeriodData.opening_shift [NeZero q] {A : NCMatching (q * m)} (D : PeriodData q m A)
    (hq : 2 ≤ q) {i : Fin (2 * m)} (hi : i < D.base i) : D.shift i = 0 ∨ D.shift i = -1 := by
  by_contra! h
  have hn : (1 : Fin q).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have hs : 1 ≤ (D.shift i).val := by
    have := h.1
    rwa [← Fin.val_ne_zero_iff, ← Nat.one_le_iff_ne_zero] at this
  have hlast : (D.shift i).val + 1 < q := by
    have h' (t : Fin q) (ht : t.val + 1 = q) : t = -1 := by
      apply eq_neg_of_add_eq_zero_left
      apply Fin.ext
      simp [Fin.val_add, ht]
    have := (D.shift i).isLt
    exact lt_of_le_of_ne this (fun he ↦ h.2 (h' _ he))
  have hsucc : D.shift i < 1 + D.shift i := by
    change _ < (1 + D.shift i).val
    rw [Fin.val_add_eq_of_add_lt (by rw [hn]; omega), hn]
    omega
  have one_le : (1 : Fin q) ≤ D.shift i := by change (1 : Fin q).val ≤ _; omega
  have hmid : sheetEquiv q m (1, i) < sheetEquiv q m (D.shift i, D.base i) :=
    sheet_lt.mpr (one_le.lt_or_eq.elim Or.inl (fun e ↦ .inr ⟨e, hi⟩))
  apply A.noncrossing (sheetEquiv q m (0, i)) (sheetEquiv q m (1, i))
    (sheetEquiv q m (D.shift i, D.base i)) (sheetEquiv q m (1 + D.shift i, D.base i))
    (sheet_lt.mpr (.inl (show (0 : Fin q).val < (1 : Fin q).val by rw [hn]; exact Nat.zero_lt_one)))
    hmid (sheet_lt.mpr (.inl hsucc))
  · simpa using D.map_site 0 i
  · exact D.map_site 1 i

-- The openings whose partners lie on the preceding sheet form nested arches.
-- Cutting just after the last such opening crosses all of them and no local arch.
private def PeriodData.cutWitness [NeZero q] {A : NCMatching (q * m)} (D : PeriodData q m A)
    (hq : 2 ≤ q) (hm : 1 ≤ m) : { g : Fin (2 * m) // ∀ i, i < D.base i →
      (D.shift i ≠ 0 ↔ i < g ∧ g ≤ D.base i) } := by
  let W := Finset.univ.filter (fun i ↦ i < D.base i ∧ D.shift i ≠ 0)
  have mem (i) : i ∈ W ↔ i < D.base i ∧ D.shift i ≠ 0 := by simp [W]
  by_cases hw : W.Nonempty
  · let a := W.max' hw
    have ha := (mem a).1 (W.max'_mem hw)
    let g : Fin (2 * m) := ⟨a.val + 1, lt_of_le_of_lt ha.1 (D.base a).isLt⟩
    have h01 : (0 : Fin q) < 1 := by
      change 0 < 1 % q
      rw [Nat.mod_eq_of_lt (by omega)]
      decide
    have rev (i) (hi : i ∈ W) : A (sheetEquiv q m (0, D.base i)) = sheetEquiv q m (1, i) := by
      have hs := (D.opening_shift hq ((mem i).1 hi).1).resolve_left ((mem i).1 hi).2
      have h := D.map_site 1 i
      rw [hs, add_neg_cancel] at h
      exact h ▸ A.involutive _
    refine ⟨g, fun i hi ↦ ⟨fun hs ↦ ?_, fun he hz ↦ ?_⟩⟩
    · have hmem := (mem i).2 ⟨hi, hs⟩
      have hle : i ≤ a := W.le_max' i hmem
      refine ⟨(show i.val < a.val + 1 from Nat.lt_succ_of_le hle), ?_⟩
      rcases hle.lt_or_eq with hlt | rfl
      · suffices D.base a ≤ D.base i from (le_trans (show g ≤ D.base a from ha.1) this)
        by_contra! hc
        exact A.noncrossing _ _ _ _
          (sheet_lt.mpr (.inr ⟨rfl, hc⟩)) (sheet_lt.mpr (.inl h01))
          (sheet_lt.mpr (.inr ⟨rfl, hlt⟩)) (rev i hmem) (rev a (W.max'_mem hw))
      · exact hi
    · have hne : i ≠ a := fun e ↦ ha.2 (e ▸ hz)
      have hlt : i < a := lt_of_le_of_ne (show i.val ≤ a.val from Nat.le_of_lt_succ he.1) hne
      have h₁ := D.map_site 0 i
      rw [zero_add, hz] at h₁
      have h₂ := (A.inside (a := sheetEquiv q m (0, i)) (i := sheetEquiv q m (0, a))
        (sheet_lt.mpr (.inr ⟨rfl, hlt⟩)) (h₁ ▸ sheet_lt.mpr (.inr ⟨rfl, he.2⟩))).2
      rw [h₁, D.map_site, zero_add, sheet_lt] at h₂
      exact h₂.elim (fun h ↦ (Nat.not_lt_zero _ h)) (fun h ↦ ha.2 h.1)
  · refine ⟨⟨0, by omega⟩, fun i hi ↦ ⟨fun hs ↦ (hw ⟨i, (mem i).2 ⟨hi, hs⟩⟩).elim, ?_⟩⟩
    exact fun h ↦ (Nat.not_lt_zero _ h.1).elim

private theorem PeriodData.cut_partner [NeZero q] {A : NCMatching (q * m)} (D : PeriodData q m A)
    (hq : 2 ≤ q) (g : Fin (2 * m)) (hg : ∀ i, i < D.base i →
      (D.shift i ≠ 0 ↔ i < g ∧ g ≤ D.base i)) (t : Fin q) (i : Fin (2 * m)) :
    A (cutSite g t i) = cutSite g t (D.base i) := by
  have forward (x : Fin (2 * m)) (hx : x < D.base x) :
      A (cutSite g t x) = cutSite g t (D.base x) := by
    unfold cutSite
    rw [D.map_site]
    by_cases hl : x < g <;> by_cases hr : D.base x < g
    · have hz : D.shift x = 0 := by by_contra hs; exact hr.not_ge ((hg x hx).1 hs).2
      simp [cutSheet, hl, hr, hz]
    · have hs := (D.opening_shift hq hx).resolve_left ((hg x hx).2 ⟨hl, not_lt.mp hr⟩)
      simp [cutSheet, hl, hr, hs, finRotate_apply]
    · exact (hl (hx.trans hr)).elim
    · have hz : D.shift x = 0 := by by_contra hs; exact hl ((hg x hx).1 hs).1
      simp [cutSheet, hl, hr, hz]
  rcases lt_or_gt_of_ne (D.base_ne i) with hi | hi
  · have hinv := (D.inv i).2
    have h := forward (D.base i) (hinv.symm ▸ hi)
    rw [hinv] at h
    exact h ▸ A.involutive _
  · exact forward i hi

private def baseAtCut [NeZero q] {A : NCMatching (q * m)} (D : PeriodData q m A)
    (hq : 2 ≤ q) (g : Fin (2 * m)) (hg : ∀ i, i < D.base i →
      (D.shift i ≠ 0 ↔ i < g ∧ g ≤ D.base i)) : { P : NCMatching m // liftAtGap q P g = A } := by
  let r := rotPerm m g.val
  let R := rotPerm (q * m) g.val
  let B := (actRot (q * m) g.val).symm A
  let f (i) := r.symm (D.base (r i))
  have sheetB (t : Fin q) (i : Fin (2 * m)) :
      B (sheetEquiv q m (t, i)) = sheetEquiv q m (t, f i) := by
    apply R.injective
    have hb := actRot_apply (q * m) g.val B (R (sheetEquiv q m (t, i)))
    change (actRot _ _ B) _ = R (B (R.symm _)) at hb
    rw [Equiv.symm_apply_apply, show actRot _ _ B = A from Equiv.apply_symm_apply ..] at hb
    rw [← hb]
    change A (rotPerm _ g.val _) = rotPerm _ g.val _
    rw [rotate_sheet, rotate_sheet]
    change A (cutSite g t (r i)) = cutSite g t (r (f i))
    simpa only [f, Equiv.apply_symm_apply] using D.cut_partner hq g hg t (r i)
  let P : NCMatching m :=
    { toFun := f
      involutive i := by simp [f, (D.inv _).2]
      no_fixed i he := D.base_ne _ (by simpa [f] using congrArg r he)
      noncrossing a b c d hab hbc hcd hac hbd :=
        B.noncrossing _ _ _ _
          (sheet_lt.mpr (.inr ⟨rfl, hab⟩)) (sheet_lt.mpr (.inr ⟨rfl, hbc⟩))
          (sheet_lt.mpr (.inr ⟨rfl, hcd⟩)) (hac ▸ sheetB 0 a) (hbd ▸ sheetB 0 b) }
  have htile : tileMatching q P = B := by
    apply NCMatching.ext
    funext x
    obtain ⟨⟨t, i⟩, rfl⟩ := (sheetEquiv q m).surjective x
    exact (tileMatching_apply t i P).trans (sheetB t i).symm
  refine ⟨actRot m g.val P, ?_⟩
  rw [liftAtGap, Equiv.symm_apply_apply, htile]
  exact Equiv.apply_symm_apply ..

private theorem lift_detects_opening [NeZero q] (hq : 2 ≤ q) (P : NCMatching m)
    (a : Opening P) (g : Fin (2 * m)) :
    liftAtGap q P g (sheetEquiv q m (0, a.1)) ≠ sheetEquiv q m (0, P a.1) ↔
      a.1 < g ∧ g ≤ P a.1 := by
  have hne : (finRotate q).symm 0 ≠ 0 := by
    intro h
    have h' := congrArg (finRotate q) h
    rw [Equiv.apply_symm_apply] at h'
    have hv := congrArg Fin.val h'
    rw [rot_one_val] at hv
    simp [show 1 < q by omega] at hv
  rw [liftAtGap_sheet]
  by_cases hl : a.1 < g <;> by_cases hr : P a.1 < g
  · simp [cutSheet, hl, hr, hr.not_ge]
  · suffices sheetEquiv q m ((finRotate q).symm 0, P a.1) ≠ sheetEquiv q m (0, P a.1) by
      simpa [cutSheet, hl, hr, not_lt.mp hr] using this
    exact fun he ↦ hne (congrArg Prod.fst ((sheetEquiv q m).injective he))
  · exact (hl (a.2.trans hr)).elim
  · simp [cutSheet, hl, hr]

private theorem lift_marks_injective [NeZero q] (hq : 2 ≤ q) (hm : 1 ≤ m) (P : NCMatching m)
    (o t : Option (Opening P)) (he : liftAtGap q P (openingGap P hm o) =
      liftAtGap q P (openingGap P hm t)) : o = t := by
  have compare (u v : Option (Opening P)) (huv : openingGap P hm u < openingGap P hm v)
      (eqv : liftAtGap q P (openingGap P hm u) = liftAtGap q P (openingGap P hm v)) : False := by
    cases v with
    | none => exact Nat.not_lt_zero _ huv
    | some a =>
      have hl := (lift_detects_opening (q := q) hq P a (openingGap P hm (some a))).2
        ⟨Nat.lt_succ_self _, a.2⟩
      rw [← eqv] at hl
      have hx := ((lift_detects_opening hq P a _).1 hl).1
      change (openingGap P hm u).val < a.1.val + 1 at huv
      exact (Nat.not_lt_of_ge (Nat.le_of_lt_succ huv)) hx
  apply openingGap_injective P hm
  exact le_antisymm (le_of_not_gt (fun h ↦ compare t o h he.symm))
    (le_of_not_gt (fun h ↦ compare o t h he))

/-- Quotienting by full-sheet rotation recovers the base matching and its distinguished face. -/
def rotInvariantEquiv (q m : ℕ) (hq : 2 ∣ q) (hq0 : 0 < q) (hm : 1 ≤ m) :
    { A : NCMatching (q * m) // actRot (q * m) (2 * m) A = A } ≃ (P : NCMatching m) × Face P := by
  have : NeZero q := ⟨hq0.ne'⟩
  have hq₂ : 2 ≤ q := Nat.le_of_dvd hq0 hq
  let up (p : (P : NCMatching m) × Face P) :
      { A : NCMatching (q * m) // actRot (q * m) (2 * m) A = A } :=
    ⟨liftMatching q hq hq0 p.1 p.2, actRot_liftMatching q hq hq0 p.1 p.2⟩
  have inj : Function.Injective up := by
    rintro ⟨P, f⟩ ⟨Q, h⟩ he
    obtain ⟨o, rfl⟩ := (openingFaceEquiv P hm).surjective f
    obtain ⟨t, rfl⟩ := (openingFaceEquiv Q hm).surjective h
    have heq := congrArg Subtype.val he
    change liftAtGap q P (openingGap P hm o) = liftAtGap q Q (openingGap Q hm t) at heq
    have hp : P = Q := by
      apply NCMatching.ext
      funext i
      have hz := congrArg (fun A : NCMatching (q * m) ↦ A (sheetEquiv q m (0, i))) heq
      rw [liftAtGap_sheet, liftAtGap_sheet] at hz
      exact congrArg Prod.snd ((sheetEquiv q m).injective hz)
    subst Q
    rw [lift_marks_injective hq₂ hm P o t heq]
  let down (A : { A : NCMatching (q * m) // actRot (q * m) (2 * m) A = A }) :
      { p : (P : NCMatching m) × Face P // up p = A } := by
    let D := periodData A.1 A.2
    let g := D.cutWitness hq₂ hm
    let P := baseAtCut D hq₂ g.1 g.2
    exact ⟨⟨P.1, faceOfGap P.1 g.1⟩, Subtype.ext P.2⟩
  exact ⟨fun A ↦ (down A).1, up, fun A ↦ (down A).2, fun p ↦ inj (down (up p)).2⟩

@[simp] theorem rotInvariantEquiv_symm_apply (q m : ℕ) (hq : 2 ∣ q) (hq0 : 0 < q) (hm : 1 ≤ m)
    (P : NCMatching m) (f : Face P) :
    ((rotInvariantEquiv q m hq hq0 hm).symm ⟨P, f⟩).1 = liftMatching q hq hq0 P f := rfl

private def walkNext (P Q : NCMatching m) (i : Fin (2 * m)) :=
  if gapColor i then Q i else P i

private theorem walk_back (P Q : NCMatching m) (i : Fin (2 * m)) :
    walkNext Q P (walkNext P Q i) = i := by
  cases h : gapColor i <;> simp [walkNext, h, partner_color, P.involutive i, Q.involutive i]

private def walkPerm (P Q : NCMatching m) : Equiv.Perm (Fin (2 * m)) :=
  ⟨walkNext P Q, walkNext Q P, walk_back P Q, walk_back Q P⟩

private theorem overlay_iff_walk (P Q : NCMatching m) :
    IsOverlayConnected P Q ↔ ∀ i j, (walkPerm P Q).SameCycle i j := by
  let S := walkPerm P Q
  constructor
  · intro conn i j
    induction conn i j with
    | refl => exact .rfl
    | @tail x y _ h ih =>
      have step : y = S x ∨ y = S.symm x := by
        cases hc : gapColor x <;> simpa [S, walkPerm, walkNext, hc, or_comm] using h
      rcases step with rfl | rfl
      · exact ih.apply_right
      · exact ih.symm_apply_right
  · intro conn i j
    obtain ⟨k, _, rfl⟩ := (conn i j).exists_pow_eq'
    suffices h : ∀ k : ℕ, Relation.ReflTransGen (fun u v ↦ v = P u ∨ v = Q u) i ((S ^ k) i) from h k
    intro k
    induction k with
    | zero => exact .refl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      apply ih.tail
      change walkNext P Q _ = _ ∨ walkNext P Q _ = _
      unfold walkNext
      split <;> simp

private def cutBit [NeZero q] (g i : Fin (2 * m)) : Fin q := if i < g then 1 else 0

private theorem lift_sheet_add [NeZero q] (P : NCMatching m) (g i : Fin (2 * m)) (t : Fin q) :
    liftAtGap q P g (sheetEquiv q m (t, i)) =
      sheetEquiv q m (t + (cutBit g (P i) - cutBit g i), P i) := by
  rw [liftAtGap_sheet]
  by_cases hi : i < g <;> by_cases hp : P i < g <;>
    simp [cutBit, cutSheet, hi, hp, finRotate_apply, sub_eq_add_neg, add_assoc]; rfl

private def depart [NeZero q] (g h i : Fin (2 * m)) : Fin q :=
  if gapColor i then cutBit h i else cutBit g i

-- The sheet change along a directed chord is the difference of its endpoint
-- indicators for the prefix before the cut on that page.
private def voltage [NeZero q] (P Q : NCMatching m) (g h i : Fin (2 * m)) : Fin q :=
  depart h g (walkPerm P Q i) - depart g h i

private theorem walk_lift [NeZero q] (P Q : NCMatching m) (g h i : Fin (2 * m)) (t : Fin q) :
    walkPerm (liftAtGap q P g) (liftAtGap q Q h) (sheetEquiv q m (t, i)) =
      sheetEquiv q m (t + voltage P Q g h i, walkPerm P Q i) := by
  have hc : gapColor (sheetEquiv q m (t, i)) = gapColor i := by
    simp [gapColor, sheet_val, Nat.mul_assoc]
  cases hi : gapColor i <;>
    simp [walkPerm, walkNext, hc, hi, voltage, depart, partner_color, lift_sheet_add]

private def prefixTerm [NeZero q] (g i : Fin (2 * m)) : Fin q :=
  if i < g then (if gapColor i then -1 else 1) else 0

private theorem sum_prefix [NeZero q] (g : Fin (2 * m)) :
    ∑ i, prefixTerm (q := q) g i = if gapColor g then 1 else 0 := by
  let term (k : ℕ) : Fin q := if k % 2 = 1 then -1 else 1
  have val (s : ℕ) : ∑ k ∈ Finset.range s, term k = if s % 2 = 1 then 1 else 0 := by
    induction s with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      by_cases hk : k % 2 = 1
      · simp [term, hk, show ¬(k + 1) % 2 = 1 by omega]
      · simp [term, hk, show (k + 1) % 2 = 1 by omega]
  simp only [prefixTerm, gapColor, beq_iff_eq]
  change (∑ i : Fin (2 * m), if i.val < g.val then term i.val else 0) = _
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ if i < g.val then term i else 0), ← Finset.sum_filter]
  have hr : (Finset.range (2 * m)).filter (· < g.val) = Finset.range g.val := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    exact fun hi ↦ hi.trans g.isLt
  rw [hr, val]

-- Partnering exchanges parity. Summing once around the base cycle cancels every
-- complete even–odd pair in each prefix, leaving the difference of the cut colors.
private theorem sum_voltage [NeZero q] (P Q : NCMatching m) (g h : Fin (2 * m)) :
    ∑ i, voltage (q := q) P Q g h i =
      (if gapColor h then 1 else 0) - (if gapColor g then 1 else 0) := by
  simp only [voltage, Finset.sum_sub_distrib]
  rw [Equiv.sum_comp (walkPerm P Q) (depart (q := q) h g), ← Finset.sum_sub_distrib,
    ← sum_prefix h, ← sum_prefix g, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases hi : gapColor i <;> by_cases hg : i < g <;> by_cases hh : i < h <;>
    simp [depart, cutBit, prefixTerm, hi, hg, hh]

private theorem walk_lift_pow [NeZero q] (P Q : NCMatching m) (g h i : Fin (2 * m)) (t : Fin q)
    (k : ℕ) : ((walkPerm (liftAtGap q P g) (liftAtGap q Q h)) ^ k) (sheetEquiv q m (t, i)) =
      sheetEquiv q m (t + ∑ l ∈ Finset.range k, voltage P Q g h ((walkPerm P Q ^ l) i),
        (walkPerm P Q ^ k) i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, walk_lift, Finset.sum_range_succ, add_assoc,
      pow_succ', Equiv.Perm.mul_apply]

private theorem walk_period [NeZero q] (P Q : NCMatching m) (c : IsOverlayConnected P Q)
    (g h i : Fin (2 * m)) (t : Fin q) :
    (walkPerm (liftAtGap q P g) (liftAtGap q Q h) ^ (2 * m)) (sheetEquiv q m (t, i)) =
      sheetEquiv q m (t + ((if gapColor h then 1 else 0) - (if gapColor g then 1 else 0)), i) := by
  let S := walkPerm P Q
  have cyc : S.IsCycleOn (Finset.univ : Finset (Fin (2 * m))) :=
    ⟨by simp, fun _ _ _ _ ↦ (overlay_iff_walk _ _).1 c _ _⟩
  let e (k : Fin (2 * m)) := (S ^ k.val) i
  have hb : Function.Bijective e := by
    apply (Fintype.bijective_iff_injective_and_card _).2
    refine ⟨fun k l he ↦ Fin.ext ?_, rfl⟩
    have hn := (cyc.pow_apply_eq_pow_apply (Finset.mem_univ i)).1 he
    simpa [Nat.ModEq, Nat.mod_eq_of_lt k.isLt, Nat.mod_eq_of_lt l.isLt] using hn
  have hsum := hb.sum_comp (voltage (q := q) P Q g h)
  change (∑ k : Fin (2 * m), voltage P Q g h ((S ^ k.val) i)) = _ at hsum
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ voltage (q := q) P Q g h ((S ^ k) i)),
    sum_voltage] at hsum
  have hend := cyc.pow_card_apply (Finset.mem_univ i)
  simp only [Finset.card_univ, Fintype.card_fin] at hend
  rw [walk_lift_pow, hsum, hend]

open Fin.NatCast in
private theorem generates_sheets [NeZero q] (d : Fin q) (hd : d = 1 ∨ d = -1) (s t : Fin q) :
    ∃ k : ℕ, s + k • d = t := by
  rcases hd with rfl | rfl
  · exact ⟨(t - s).val, by simp⟩
  · exact ⟨(s - t).val, by simp⟩

private theorem liftAtGap_connected_iff [NeZero q] (hq : 2 ≤ q) (hm : 1 ≤ m)
    (P Q : NCMatching m) (g h : Fin (2 * m)) :
    IsOverlayConnected (liftAtGap q P g) (liftAtGap q Q h) ↔
      IsOverlayConnected P Q ∧ gapColor g ≠ gapColor h := by
  let U := walkPerm (liftAtGap q P g) (liftAtGap q Q h)
  let d : Fin q := (if gapColor h then 1 else 0) - (if gapColor g then 1 else 0)
  constructor
  · intro conn
    have top := (overlay_iff_walk _ _).1 conn
    have base : IsOverlayConnected P Q := by
      apply (overlay_iff_walk _ _).2
      intro i j
      obtain ⟨k, _, hk⟩ := (top (sheetEquiv q m (0, i)) (sheetEquiv q m (0, j))).exists_pow_eq'
      rw [walk_lift_pow] at hk
      exact ⟨(k : ℤ), by simpa using congrArg Prod.snd ((sheetEquiv q m).injective hk)⟩
    refine ⟨base, fun he ↦ ?_⟩
    let t : Fin q := 0
    let i : Fin (2 * m) := ⟨0, by omega⟩
    have ret := walk_period P Q base g h i t
    rw [he, sub_self, add_zero] at ret
    have cyc : U.IsCycleOn (Finset.univ : Finset (Fin (2 * (q * m)))) :=
      ⟨by simp, fun _ _ _ _ ↦ top _ _⟩
    have hd := (cyc.pow_apply_eq (Finset.mem_univ _)).1 ret
    simp only [Finset.card_univ, Fintype.card_fin] at hd
    have hle := Nat.le_of_dvd (show 0 < 2 * m by omega) hd
    have hbig := Nat.mul_le_mul_right m hq
    omega
  · rintro ⟨base, hc⟩
    apply (overlay_iff_walk _ _).2
    intro x y
    obtain ⟨⟨s, i⟩, rfl⟩ := (sheetEquiv q m).surjective x
    obtain ⟨⟨t, j⟩, rfl⟩ := (sheetEquiv q m).surjective y
    obtain ⟨l, _, hl⟩ := ((overlay_iff_walk P Q).1 base i j).exists_pow_eq'
    have lift := walk_lift_pow P Q g h i s l
    rw [hl] at lift
    let u := s + ∑ k ∈ Finset.range l, voltage P Q g h ((walkPerm P Q ^ k) i)
    have first : U.SameCycle (sheetEquiv q m (s, i)) (sheetEquiv q m (u, j)) :=
      ⟨(l : ℤ), by simpa only [zpow_natCast] using lift⟩
    have hd : d = 1 ∨ d = -1 := by
      cases h₁ : gapColor g <;> cases h₂ : gapColor h <;> simp_all [d]
    obtain ⟨k, hk⟩ := generates_sheets d hd u t
    have last (b : ℕ) : U.SameCycle (sheetEquiv q m (u, j))
        (sheetEquiv q m (u + b • d, j)) := by
      induction b with
      | zero => simpa using Equiv.Perm.SameCycle.refl U (sheetEquiv q m (u, j))
      | succ b ih =>
        apply ih.trans
        refine ⟨((2 * m : ℕ) : ℤ), ?_⟩
        simpa only [zpow_natCast, succ_nsmul, ← add_assoc] using
          walk_period P Q base g h j (u + b • d)
    exact first.trans (hk ▸ last k)

/-- A power-of-two lift is connected exactly for a connected base and opposite marked colors. -/
theorem isOverlayConnected_liftMatching_pow_two_iff (a : ℕ) (ha : 1 ≤ a) (hm : 1 ≤ m)
    (P Q : NCMatching m) (f : Face P) (h : Face Q) :
    IsOverlayConnected
      (liftMatching (2 ^ a) (dvd_pow_self _ (by omega)) (Nat.two_pow_pos _) P f)
      (liftMatching (2 ^ a) (dvd_pow_self _ (by omega)) (Nat.two_pow_pos _) Q h) ↔
      IsOverlayConnected P Q ∧ f.color ≠ h.color := by
  obtain ⟨g, rfl⟩ := Quotient.exists_rep f
  obtain ⟨j, rfl⟩ := Quotient.exists_rep h
  exact liftAtGap_connected_iff (q := 2 ^ a) (Nat.le_of_dvd (Nat.two_pow_pos _) (dvd_pow_self _
    (by omega : a ≠ 0))) hm P Q g j

end Lift

end ModuloFourMeanders
