import ModuloFourMeanders.Mod4.EvenClosed

/-! # Even semi-meanders -/

namespace ModuloFourMeanders

private abbrev tipColor (m : ℕ) := m % 2 == 1

private def semiLiftEquiv (m : ℕ) (hm : 1 ≤ m) :
    { P : SemiMeander (2 * m) // actHalfTurn (2 * m) P.1 = P.1 } ≃
      (P : SemiMeander m) × { f : Face P.1 // f.color ≠ tipColor m } := by
  let e := rotInvariantEquiv 2 m (by decide) (by decide) hm
  let up (P : NCMatching m) := liftMatching 2 (by decide) (by decide) P
  have hc (P : NCMatching m) (f : Face P) :
      IsOverlayConnected (up P f) (rainbow (2 * m)) ↔
      IsOverlayConnected P (rainbow m) ∧ f.color ≠ tipColor m := by
    rw [rainbow_two_mul_eq_lift hm]
    exact isOverlayConnected_liftMatching_pow_two_iff 1 (by decide) hm _ _ _ _
  let fixed := { P : NCMatching (2 * m) // actHalfTurn (2 * m) P = P }
  let flip : { P : SemiMeander (2 * m) // actHalfTurn (2 * m) P.1 = P.1 } ≃
      { P : fixed // IsOverlayConnected P.1 (rainbow (2 * m)) } :=
    ⟨fun P ↦ ⟨⟨P.1.1, P.2⟩, P.1.2⟩, fun P ↦ ⟨⟨P.1.1, P.2⟩, P.1.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  apply flip.trans
  let data := (P : NCMatching m) × Face P
  let good (d : data) := IsOverlayConnected d.1 (rainbow m) ∧ d.2.color ≠ tipColor m
  let lift := e.symm.subtypeEquiv (p := good)
    (q := fun P ↦ IsOverlayConnected P.1 (rainbow (2 * m))) (fun d ↦ (hc d.1 d.2).symm)
  apply lift.symm.trans
  exact ⟨fun d ↦ ⟨⟨d.1.1, d.2.1⟩, d.1.2, d.2.2⟩,
    fun d ↦ ⟨⟨d.1.1, d.2.1⟩, d.1.2, d.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

theorem semiMeander_halfTurn_fixed_card (m : ℕ) (hm : 1 ≤ m) :
    Fintype.card { P : SemiMeander (2 * m) // actHalfTurn (2 * m) P.1 = P.1 } =
      (m / 2 + 1) * semiMeanderCount m := by
  have count (P : SemiMeander m) :
      Fintype.card { f : Face P.1 // f.color ≠ tipColor m } = m / 2 + 1 := by
    let pq : ClosedMeander m := ⟨(P.1, rainbow m), P.2⟩
    by_cases h : m % 2 = 1
    · have e := whiteFaceCount_snd_eq_blackFaceCount_fst hm pq
      change whiteFaceCount (rainbow m) = blackFaceCount P.1 at e
      rw [whiteFaceCount_rainbow hm] at e
      simpa [tipColor, h, blackFaceCount, show (m + 1) / 2 = m / 2 + 1 by omega] using e.symm
    · have e := blackFaceCount_snd_eq_whiteFaceCount_fst hm pq
      change blackFaceCount (rainbow m) = whiteFaceCount P.1 at e
      rw [blackFaceCount_rainbow hm] at e
      have hz : m % 2 = 0 := by omega
      simpa [tipColor, hz, whiteFaceCount] using e.symm
  rw [Fintype.card_congr (semiLiftEquiv m hm), Fintype.card_sigma]
  simp [count, semiMeanderCount, show m ≠ 0 by omega, Nat.mul_comm]

theorem semiMeander_actReflEdge_no_fixed (m : ℕ) (hm : 2 ≤ m) (P : SemiMeander (2 * m)) :
    actReflEdge (2 * m) P.1 ≠ P.1 := by
  intro he
  let n := 2 * m
  let p := P.1.toFun
  let s := (rainbow n).toFun
  have hp : Function.Involutive p := P.1.involutive
  have hs : Function.Involutive s := (rainbow n).involutive
  have comm (i) : s (p i) = p (s i) := by
    have h := congrArg (fun Q : NCMatching n ↦ Q (s i)) he
    change s (p (s (s i))) = _ at h
    rwa [hs] at h
  let z : Fin (2 * n) := ⟨0, by dsimp [n]; omega⟩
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
  dsimp [n] at bound
  omega

/-! A matching symmetric in the edge axis is determined by its first half.
A chord crossing the axis joins a site to its own mirror. Its image in the
quotient is an exposed fixed site. -/

namespace ReflectionFold

/-- A partial page on one side of a reflection axis. -/
@[ext]
structure Page (n : ℕ) where
  /-- An unmatched site is its own partner. -/
  partner : Fin n → Fin n
  inv : Function.Involutive partner
  nc : ∀ a b c d, a < b → b < c → c < d → partner a = c → partner b ≠ d
  exposed : ∀ i, partner i = i → ∀ a, ¬ (a < i ∧ i < partner a)

private def L {n} (i : Fin n) : Fin (2 * n) := ⟨i.val, by have := i.isLt; omega⟩
private def U {n} (i : Fin n) : Fin (2 * n) := (L i).rev

private theorem sides {n} (x : Fin (2 * n)) : (∃ i, x = L i) ∨ ∃ i, x = U i := by
  by_cases h : x.val < n
  · exact .inl ⟨⟨_, h⟩, rfl⟩
  · have hx : x.rev.val < n := by simp only [Fin.rev]; have := x.isLt; omega
    exact .inr ⟨⟨_, hx⟩, (Fin.rev_rev x).symm⟩

private theorem lu {n} (i j : Fin n) : L i < U j := by
  change i.val < 2 * n - (j.val + 1)
  have := i.isLt
  have := j.isLt
  omega

private theorem ll {n} (i j : Fin n) : L i < L j ↔ i < j := Iff.rfl

private theorem uu {n} (i j : Fin n) : U i < U j ↔ j < i := Fin.rev_lt_rev

private theorem leq {n} (i j : Fin n) : L i = L j ↔ i = j :=
  ⟨fun h ↦ Fin.ext (congrArg (fun x : Fin (2 * n) ↦ x.val) h), congrArg L⟩

private theorem ueq {n} (i j : Fin n) : U i = U j ↔ i = j :=
  Fin.rev_injective.eq_iff.trans (leq i j)

private def foldSite {n} (i : Fin (2 * n)) : Fin n :=
  if h : i.val < n then ⟨_, h⟩ else ⟨i.rev.val, by simp only [Fin.rev]; have := i.isLt; omega⟩

private theorem foldL {n} (i : Fin n) : foldSite (L i) = i := by
  simp [foldSite, L, i.isLt]

private theorem foldU {n} (i : Fin n) : foldSite (U i) = i := by
  have h : ¬ (U i).val < n := by change ¬ 2 * n - (i.val + 1) < n; have := i.isLt; omega
  simp only [foldSite, h, ↓reduceDIte]
  simp [U, L]

private def partner {n} (Q : Page n) (i : Fin (2 * n)) : Fin (2 * n) :=
  let j := foldSite i
  if Q.partner j = j then i.rev else if i.val < n then L (Q.partner j) else U (Q.partner j)

private theorem partnerL {n} (Q : Page n) (j : Fin n) :
    partner Q (L j) = if Q.partner j = j then U j else L (Q.partner j) := by
  simp [partner, L, U, j.isLt, foldSite]

private theorem partnerU {n} (Q : Page n) (j : Fin n) :
    partner Q (U j) = if Q.partner j = j then L j else U (Q.partner j) := by
  have h : ¬ (U j).val < n := by change ¬ 2 * n - (j.val + 1) < n; have := j.isLt; omega
  simp only [partner, foldU, h, ↓reduceIte]
  rw [show (U j).rev = L j from Fin.rev_rev _]

private theorem eqLL {n} (Q : Page n) (i j : Fin n) :
    partner Q (L i) = L j ↔ Q.partner i ≠ i ∧ Q.partner i = j := by
  by_cases h : Q.partner i = i <;> simp [partnerL, h, (lu j i).ne', leq]

private theorem eqLU {n} (Q : Page n) (i j : Fin n) :
    partner Q (L i) = U j ↔ Q.partner i = i ∧ i = j := by
  by_cases h : Q.partner i = i <;> simp [partnerL, h, (lu _ j).ne, ueq]

private theorem eqUU {n} (Q : Page n) (i j : Fin n) :
    partner Q (U i) = U j ↔ Q.partner i ≠ i ∧ Q.partner i = j := by
  by_cases h : Q.partner i = i <;> simp [partnerU, h, (lu i j).ne, ueq]

/-- Mirror the internal chords and join unmatched sites across the axis. -/
def double {n} (Q : Page n) : NCMatching n where
  toFun := partner Q
  involutive := by
    intro x
    rcases sides x with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> by_cases h : Q.partner i = i <;>
      first | solve | simp only [partnerL, partnerU, h, ↓reduceIte]
            | simp only [partnerL, partnerU, h, ↓reduceIte, Q.inv i, Ne.symm h]
  no_fixed := by
    intro x
    rcases sides x with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp [eqLL, eqUU]
  noncrossing := by
    intro a b c d hab hbc hcd hac hbd
    rcases sides a with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
      rcases sides b with ⟨b, rfl⟩ | ⟨b, rfl⟩ <;>
      rcases sides c with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;>
      rcases sides d with ⟨d, rfl⟩ | ⟨d, rfl⟩ <;>
      simp only [ll, uu, (lu _ _).not_gt, eqLL, eqUU, eqLU] at *
    all_goals grind [Q.nc, Q.exposed, Q.inv _]

private theorem double_refl {n} (Q : Page n) : actReflEdge n (double Q) = double Q := by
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

private theorem mirror_cross {n} (P : NCMatching n) (hr : actReflEdge n P = P)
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

private def restrictPage {n} (P : NCMatching n) (hr : actReflEdge n P = P) : Page n := by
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

private theorem double_restrict {n} (P : NCMatching n) (hr : actReflEdge n P = P) :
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

private theorem restrict_double {n} (Q : Page n) : restrictPage (double Q) (double_refl Q) = Q := by
  apply Page.ext
  funext i
  change foldSite (partner Q (L i)) = _
  rw [partnerL]
  split_ifs with h <;> simp [foldL, foldU, *]

/-- The other axis reverses each half separately. -/
def halfReflect (n : ℕ) := halfTurnPerm n * reflEdgePerm n

private theorem halfReflect_L {n} (i : Fin n) : halfReflect n (L i) = L i.rev := by
  apply Fin.ext
  change (halfTurnPerm n (L i).rev).val = _
  rw [halfTurnPerm_val]
  change (if 2 * n - (i.val + 1) < n then _ else 2 * n - (i.val + 1) - n) = n - (i.val + 1)
  have := i.isLt
  split_ifs <;> omega

private theorem halfReflect_U {n} (i : Fin n) : halfReflect n (U i) = U i.rev := by
  change halfTurnPerm n (L i).rev.rev = _
  rw [Fin.rev_rev]
  apply Fin.ext
  rw [halfTurnPerm_val]
  change (if i.val < n then i.val + n else _) = 2 * n - (n - (i.val + 1) + 1)
  have := i.isLt
  split_ifs
  omega

private theorem double_connected {n} (hn : 0 < n) (Q : Page n) :
    IsOverlayConnected (double Q) (halfReflect n) ↔
      IsOverlayConnected Q.partner Fin.rev ∧ ∃ i, Q.partner i = i := by
  have mp (i) : foldSite (double Q i) = Q.partner (foldSite i) := by
    change foldSite (partner Q i) = _
    rcases sides i with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> by_cases h : Q.partner i = i <;>
      simp [partnerL, partnerU, h, foldL, foldU]
  have ms (i) : foldSite (halfReflect n i) = (foldSite i).rev := by
    rcases sides i with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      simp only [halfReflect_L, halfReflect_U, foldL, foldU]
  have iff (i : Fin n) (h : Q.partner i = i) : IsOverlayConnected (double Q) (halfReflect n) ↔
      IsOverlayConnected Q.partner Fin.rev := by
    have hs : Function.Involutive (halfReflect n) := by
      intro j
      rcases sides j with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
        simp only [halfReflect_L, halfReflect_U, Fin.rev_rev]
    apply isOverlayConnected_cover_iff (double Q).involutive hs Q.inv Fin.rev_involutive foldSite
      (fun j ↦ ⟨_, foldL j⟩) mp ms (L i)
    intro y hy
    rcases sides y with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;> simp only [foldL, foldU] at hy <;> subst j
    · exact .refl
    · exact .single (.inl (by change U i = partner Q (L i); simp [partnerL, h]))
  constructor
  · intro hc
    have ex : ∃ i, Q.partner i = i := by
      by_contra! h
      let z : Fin n := ⟨0, by omega⟩
      have all (x : Fin (2 * n)) : ∃ j : Fin n, x = L j := by
        induction hc (L z) x with
        | refl => exact ⟨_, rfl⟩
        | tail _ step ih =>
          obtain ⟨j, rfl⟩ := ih
          rcases step with rfl | rfl
          · exact ⟨Q.partner j, by change partner Q (L j) = _; simp [partnerL, h]⟩
          · exact ⟨_, halfReflect_L _⟩
      obtain ⟨j, eqn⟩ := all (U z)
      exact (lu j z).ne' eqn
    obtain ⟨i, hi⟩ := ex
    exact ⟨(iff i hi).mp hc, i, hi⟩
  · rintro ⟨hc, i, hi⟩
    exact (iff i hi).mpr hc

/-- Connected quotient pages with a chord across the reflection axis. -/
def Diagram (n : ℕ) :=
  { Q : Page n // IsOverlayConnected Q.partner Fin.rev ∧ ∃ i, Q.partner i = i }

/-- Folding and doubling a connected symmetric matching are inverse. -/
def equiv (n : ℕ) (hn : 0 < n) :
    { P : NCMatching n // actReflEdge n P = P ∧ IsOverlayConnected P (halfReflect n) } ≃
      Diagram n where
  toFun P := ⟨restrictPage P.1 P.2.1,
    (double_connected hn _).mp ((double_restrict P.1 P.2.1).symm ▸ P.2.2)⟩
  invFun Q := ⟨double Q.1, double_refl _, (double_connected hn _).mpr Q.2⟩
  left_inv P := Subtype.ext (double_restrict P.1 P.2.1)
  right_inv Q := Subtype.ext (restrict_double Q.1)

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

/-- A connected overlay of two partial matchings has at most two unmatched endpoints. -/
theorem fixed_bound {n} (hn : 0 < n) (p q : Fin n → Fin n) (hp : Function.Involutive p)
    (hq : Function.Involutive q) (hc : IsOverlayConnected p q) :
    Fintype.card { i // p i = i } + Fintype.card { i // q i = i } ≤ 2 := by
  classical
  let E := { i // i < p i } ⊕ { i // i < q i }
  let edge : E → Sym2 (Fin n) := Sum.elim (fun i : { i // i < p i } ↦ Sym2.mk i.val (p i))
    (fun i : { i // i < q i } ↦ Sym2.mk i.val (q i))
  let G := SimpleGraph.fromEdgeSet (Set.range edge)
  have move (f : Fin n → Fin n) (inv : Function.Involutive f)
      (make : ∀ i, i < f i → Sym2.mk i (f i) ∈ Set.range edge) (i : Fin n) :
      G.Reachable i (f i) := by
    rcases lt_trichotomy i (f i) with lt | eq | gt
    · exact ((SimpleGraph.fromEdgeSet_adj _).mpr ⟨make i lt, lt.ne⟩).reachable
    · exact eq ▸ .rfl
    · have adj : G.Adj (f i) (f (f i)) :=
        (SimpleGraph.fromEdgeSet_adj _).mpr ⟨make _ (by rwa [inv]), by rw [inv]; exact gt.ne⟩
      rw [inv] at adj
      exact adj.symm.reachable
  have connected : G.Connected := (SimpleGraph.connected_iff_exists_forall_reachable G).mpr
    ⟨⟨0, hn⟩, by
      intro y
      induction hc ⟨0, hn⟩ y with
      | refl => exact .rfl
      | tail _ step ih =>
        rcases step with rfl | rfl
        · exact ih.trans (move p hp (fun i hi ↦ ⟨.inl ⟨i, hi⟩, rfl⟩) _)
        · exact ih.trans (move q hq (fun i hi ↦ ⟨.inr ⟨i, hi⟩, rfl⟩) _)⟩
  have edge_mem (i : E) : edge i ∈ G.edgeSet := by
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    refine ⟨⟨i, rfl⟩, ?_⟩
    cases i with
    | inl i => exact i.2.ne
    | inr i => exact i.2.ne
  let e (i : E) : G.edgeSet := ⟨edge i, edge_mem i⟩
  have onto : Function.Surjective e := by
    rintro ⟨u, hu⟩
    obtain ⟨i, rfl⟩ := (SimpleGraph.edgeSet_fromEdgeSet _ ▸ hu).1
    exact ⟨i, rfl⟩
  have edges := Nat.card_le_card_of_surjective e onto
  change Nat.card _ ≤ Nat.card (_ ⊕ _) at edges
  rw [Nat.card_sum] at edges
  simp only [← Nat.card_eq_fintype_card] at *
  have vertices := connected.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_fin] at vertices
  have pp := pair_count p hp
  have qq := pair_count q hq
  simp only [← Nat.card_eq_fintype_card, Nat.card_fin] at pp qq
  omega

/-- Rotate the standard folded picture to a specified pair of axes. -/
def rotatedEquiv (n k : ℕ) (hn : 0 < n) (s t : Fin (2 * n) → Fin (2 * n))
    (hs : ∀ i, s (rotPerm n k i) = rotPerm n k i.rev)
    (ht : ∀ i, t (rotPerm n k i) = rotPerm n k (halfReflect n i)) :
    { P : NCMatching n // Function.Commute s P.toFun ∧ IsOverlayConnected P t } ≃ Diagram n := by
  let e := rotPerm n k
  let A := actRot n k
  have act (P : NCMatching n) (i) : A P (e i) = e (P i) := by
    simpa only [A, e, Equiv.symm_apply_apply] using actRot_apply n k P (e i)
  have rotate := A.subtypeEquiv (p := fun P ↦ actReflEdge n P = P ∧
    IsOverlayConnected P (halfReflect n))
    (q := fun P : NCMatching n ↦ Function.Commute s P.toFun ∧ IsOverlayConnected P t) (by
      intro P
      apply and_congr
      · constructor
        · intro h x
          change s (A P x) = A P (s x)
          obtain ⟨i, rfl⟩ := e.surjective x
          rw [act, hs, hs, act]
          exact congrArg e (show (P i).rev = P i.rev from
            (by simpa only [Fin.rev_rev] using
              (show (P i.rev.rev).rev = P i.rev from congrArg (fun Q : NCMatching n ↦ Q i.rev) h)))
        · intro h
          apply NCMatching.ext
          funext i
          change (P i.rev).rev = P i
          apply e.injective
          have eqn : s (A P (e i.rev)) = A P (s (e i.rev)) := h _
          rw [act, hs, hs, act, Fin.rev_rev] at eqn
          exact eqn
      · have h := isOverlayConnected_conj e P (halfReflect n)
        have he : e ∘ halfReflect n ∘ e.symm = t := funext fun x ↦ by
          obtain ⟨i, rfl⟩ := e.surjective x
          simpa only [Function.comp_apply, Equiv.symm_apply_apply] using (ht i).symm
        rw [he] at h
        exact (show (A P).toFun = e ∘ P ∘ e.symm from funext (actRot_apply n k P)) ▸ h.symm)
  exact rotate.symm.trans (equiv n hn)

theorem rotate_halfTurn (n k : ℕ) (i : Fin (2 * n)) :
    rotPerm n k (halfTurnPerm n i) = halfTurnPerm n (rotPerm n k i) :=
  DFunLike.congr_fun (Commute.pow_pow_self (finRotate (2 * n)) k n).eq i

private structure Ends (m : ℕ) extends Page (2 * m) where
  a : Fin (2 * m)
  b : Fin (2 * m)
  lt : a < b
  fix_iff : ∀ i, partner i = i ↔ i = a ∨ i = b

private noncomputable def endpoints {m} (D : Diagram (2 * m)) (hm : 0 < m) : Ends m := by
  classical
  let Q := D.1
  let S := Finset.univ.filter (fun i ↦ Q.partner i = i)
  have bound := fixed_bound (show 0 < 2 * m by omega) Q.partner Fin.rev Q.inv
    Fin.rev_involutive D.2.1
  have pp := pair_count Q.partner Q.inv
  rw [Fintype.card_fin] at pp
  have pos : 0 < Fintype.card { x // Q.partner x = x } := Fintype.card_pos_iff.mpr
    ⟨D.2.2.choose, D.2.2.choose_spec⟩
  have size : S.card = 2 := by
    rw [show S.card = Fintype.card { x // Q.partner x = x } from (Fintype.card_subtype _).symm]
    omega
  have ex : ∃ a b, a < b ∧ ∀ i, Q.partner i = i ↔ i = a ∨ i = b := by
    obtain ⟨a, b, ne, eqn⟩ := Finset.card_eq_two.mp size
    have fix (i) : Q.partner i = i ↔ i = a ∨ i = b := by
      simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton] using (show i ∈ S ↔ i ∈ ({a, b} : Finset _) by rw [eqn])
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact ⟨a, b, lt, fix⟩
    · exact ⟨b, a, gt, fun i ↦ (fix i).trans or_comm⟩
  exact ⟨Q, ex.choose, ex.choose_spec.choose, ex.choose_spec.choose_spec.1,
    ex.choose_spec.choose_spec.2⟩

private def mid {m} (i : Fin (2 * m)) : Fin (2 * (m + 1)) := i.succ.castSucc
private def tip (m : ℕ) : Fin (2 * (m + 1)) := Fin.last (2 * m + 1)

private theorem mid_ne {m} (i : Fin (2 * m)) : mid i ≠ 0 ∧ mid i ≠ tip m := by
  constructor <;> intro h <;> have v := congrArg Fin.val h
  · change i.val + 1 = 0 at v
    omega
  · change i.val + 1 = 2 * m + 1 at v
    have := i.isLt
    omega

private theorem parts {m} (x : Fin (2 * (m + 1))) : x = 0 ∨ x = tip m ∨ ∃ i, x = mid i := by
  by_cases lo : x.val = 0
  · exact .inl (Fin.ext lo)
  by_cases hi : x.val = 2 * m + 1
  · exact .inr (.inl (Fin.ext hi))
  have := x.isLt
  exact .inr (.inr ⟨⟨x.val - 1, by omega⟩, Fin.ext (by change x.val = x.val - 1 + 1; omega)⟩)

private theorem mid_lt {m} (i j : Fin (2 * m)) : mid i < mid j ↔ i < j := Fin.succ_lt_succ_iff
private theorem mid_eq {m} (i j : Fin (2 * m)) : mid i = mid j ↔ i = j :=
  ⟨fun e ↦ Fin.succ_inj.mp (Fin.castSucc_injective _ e), congrArg mid⟩

private def inner {m} (x : Fin (2 * (m + 1))) (h : x ≠ 0) (k : x ≠ tip m) : Fin (2 * m) :=
  ⟨x.val - 1, by
    have := x.isLt
    have hh : x.val ≠ 0 := fun e ↦ h (Fin.ext e)
    have kk : x.val ≠ 2 * m + 1 := fun e ↦ k (Fin.ext e)
    omega⟩

private theorem mid_inner {m} (x : Fin (2 * (m + 1))) (h k) : mid (inner x h k) = x := by
  apply Fin.ext
  change x.val - 1 + 1 = x.val
  have : x.val ≠ 0 := fun e ↦ h (Fin.ext e)
  omega

private def outer {m} (Q : Ends m) (x : Fin (2 * (m + 1))) : Fin (2 * (m + 1)) :=
  if lo : x = 0 then mid Q.a else if hi : x = tip m then mid Q.b else
    let i := inner x lo hi
    if i = Q.a then 0 else if i = Q.b then tip m else mid (Q.partner i)

private theorem outer_lo {m} (Q : Ends m) : outer Q 0 = mid Q.a := by simp [outer]

private theorem tip_ne (m : ℕ) : tip m ≠ 0 := by
  intro h
  have v := congrArg Fin.val h
  change 2 * m + 1 = 0 at v
  omega

private theorem outer_hi {m} (Q : Ends m) : outer Q (tip m) = mid Q.b := by
  simp [outer, tip_ne]

private theorem outer_mid {m} (Q : Ends m) (i : Fin (2 * m)) :
    outer Q (mid i) = if i = Q.a then 0 else if i = Q.b then tip m else mid (Q.partner i) := by
  simp only [outer, (mid_ne i).1, (mid_ne i).2, ↓reduceDIte]
  rfl

private def joinEnds {m} (Q : Ends m) : NCMatching (m + 1) := by
  have fa := (Q.fix_iff Q.a).mpr (.inl rfl)
  have fb := (Q.fix_iff Q.b).mpr (.inr rfl)
  have inv := Q.inv
  have ne (i) (ha : i ≠ Q.a) (hb : i ≠ Q.b) : Q.partner i ≠ Q.a ∧ Q.partner i ≠ Q.b :=
    ⟨fun e ↦ ha (inv.injective (e.trans fa.symm)), fun e ↦ hb (inv.injective (e.trans fb.symm))⟩
  refine ⟨outer Q, ?_, ?_, ?_⟩
  · intro x
    rcases parts x with rfl | rfl | ⟨i, rfl⟩
    · simp [outer_lo, outer_mid]
    · simp [outer_hi, outer_mid, Q.lt.ne']
    · by_cases ha : i = Q.a
      · simp [ha, outer_mid, outer_lo]
      by_cases hb : i = Q.b
      · simp [hb, outer_mid, outer_hi, Q.lt.ne']
      · simp [outer_mid, ha, hb, (ne i ha hb).1, (ne i ha hb).2, inv i]
  · intro x
    rcases parts x with rfl | rfl | ⟨i, rfl⟩
    · exact (outer_lo Q) ▸ (mid_ne _).1
    · exact (outer_hi Q) ▸ (mid_ne _).2
    · rw [outer_mid]
      split_ifs with ha hb
      · exact (mid_ne _).1.symm
      · exact (mid_ne _).2.symm
      · exact fun eqn ↦ ((Q.fix_iff i).mp ((mid_eq _ _).mp eqn)).elim ha hb
  · intro a b c d hab hbc hcd hac hbd
    have nlo (x : Fin (2 * (m + 1))) : ¬ x < 0 := (Fin.zero_le _).not_gt
    have nhi (x : Fin (2 * (m + 1))) : ¬ tip m < x := (Fin.le_last _).not_gt
    have mm (i j) (e : outer Q (mid i) = mid j) : Q.partner i = j := by
      rw [outer_mid] at e
      split_ifs at e <;> first | exact False.elim ((mid_ne j).1 e.symm)
                               | exact False.elim ((mid_ne j).2 e.symm) | exact (mid_eq _ _).mp e
    have mh (i) (e : outer Q (mid i) = tip m) : i = Q.b := by
      rw [outer_mid] at e
      split_ifs at e <;> first | assumption | exact False.elim (tip_ne m e.symm)
                               | exact False.elim ((mid_ne _).2 e)
    rcases parts a with rfl | rfl | ⟨a, rfl⟩ <;> rcases parts b with rfl | rfl | ⟨b, rfl⟩ <;>
      first | exact False.elim (nlo _ hab) | exact False.elim (nhi _ hab)
            | exact False.elim (nhi _ hbc) | skip
    all_goals rcases parts c with rfl | rfl | ⟨c, rfl⟩ <;>
      first | exact False.elim (nlo _ hbc) | exact False.elim (nhi _ hcd) | skip
    all_goals rcases parts d with rfl | rfl | ⟨d, rfl⟩ <;>
      first | exact False.elim (nlo _ hcd) | skip
    all_goals simp only [outer_lo, mid_eq, mid_lt] at *
    all_goals grind [Q.nc, Q.exposed, Q.inv _, Q.lt]

private theorem ends_path {m} (Q : Ends m) : OverlayPath Q.partner Fin.rev Q.a Q.b := by
  classical
  let c := OverlayPath Q.partner Fin.rev Q.a
  let p (x : { i // c i }) : { i // c i } := ⟨Q.partner x.1, x.2.tail (.inl rfl)⟩
  let r (x : { i // c i }) : { i // c i } := ⟨x.1.rev, x.2.tail (.inr rfl)⟩
  have even := card_mod_two_of_free_involution r (fun x ↦ Subtype.ext (Fin.rev_rev _))
    (fun x h ↦ (rainbow m).no_fixed x.1 (congrArg Subtype.val h))
  have cnt := pair_count p (fun x ↦ Subtype.ext (Q.inv x.1))
  by_contra h
  have one : Fintype.card { x // p x = x } = 1 := by
    apply Fintype.card_eq_one_iff.mpr
    refine ⟨⟨⟨Q.a, .refl⟩, Subtype.ext ((Q.fix_iff _).mpr (.inl rfl))⟩, ?_⟩
    intro y
    apply Subtype.ext
    apply Subtype.ext
    have alt := (Q.fix_iff _).mp (congrArg Subtype.val y.2)
    exact alt.resolve_right (fun e ↦ h (e ▸ y.1.2))
  simp only [← Nat.card_eq_fintype_card] at one cnt even
  omega

private theorem mid_rev {m} (i : Fin (2 * m)) : (mid i).rev = mid i.rev := by
  apply Fin.ext
  change 2 * (m + 1) - (i.val + 1 + 1) = 2 * m - (i.val + 1) + 1
  have := i.isLt
  omega

private theorem join_connected {m} (Q : Ends m) :
    IsOverlayConnected (joinEnds Q) (rainbow (m + 1)) ↔ IsOverlayConnected Q.partner Fin.rev := by
  let big := OverlayPath (outer Q) (@Fin.rev (2 * (m + 1)))
  let small := OverlayPath Q.partner (@Fin.rev (2 * m))
  let π (i : Fin (2 * (m + 1))) := if l : i = 0 then Q.a else if h : i = tip m then Q.b
    else inner i l h
  have lo : π 0 = Q.a := by simp [π]
  have hi : π (tip m) = Q.b := by simp [π, tip_ne]
  have old (i) : π (mid i) = i := by simp [π, (mid_ne i).1, (mid_ne i).2]; rfl
  have fa := (Q.fix_iff _).mpr (.inl rfl)
  have fb := (Q.fix_iff _).mpr (.inr rfl)
  have rev0 : (0 : Fin (2 * (m + 1))).rev = tip m := Fin.ext (by change _ - 1 = 2 * m + 1; omega)
  have rev1 : (tip m).rev = 0 := rev0 ▸ Fin.rev_rev _
  constructor
  · intro hc x y
    have visit (i j) (w : big i j) : small (π i) (π j) := by
      induction w with
      | refl => exact .refl
      | @tail u v _ step ih =>
        apply ih.trans
        rcases step with rfl | rfl
        · rcases parts u with rfl | rfl | ⟨i, rfl⟩
          · rw [outer_lo, old, lo]
          · rw [outer_hi, old, hi]
          · rw [outer_mid, old]
            split_ifs with h h
            · rw [h, lo]
            · rw [h, hi]
            · rw [old]
              exact .single (.inl rfl)
        · rcases parts u with rfl | rfl | ⟨i, rfl⟩
          · rw [rev0, lo, hi]
            exact ends_path Q
          · rw [rev1, hi, lo]
            exact (ends_path Q).reverse Q.inv Fin.rev_involutive
          · rw [mid_rev, old, old]
            exact .single (.inr rfl)
    simpa only [old] using visit _ _ (hc (mid x) (mid y))
  · intro hc x y
    have lift (i j) : big (mid i) (mid j) := by
      induction hc i j with
      | refl => exact .refl
      | @tail u v _ step ih =>
        rcases step with rfl | rfl
        · by_cases h : Q.partner u = u
          · simpa only [h] using ih
          have ne := mt (Q.fix_iff u).mpr h
          exact ih.tail (.inl (by simp [outer_mid, (not_or.mp ne).1, (not_or.mp ne).2]))
        · exact ih.tail (.inr (mid_rev u).symm)
    have toMid (i) : big i (mid (π i)) := by
      rcases parts i with rfl | rfl | ⟨i, rfl⟩
      · exact .single (.inl (lo ▸ (outer_lo Q).symm))
      · exact .single (.inl (hi ▸ (outer_hi Q).symm))
      · rw [old]
    exact ((toMid x).trans (lift _ _)).trans
      ((toMid y).reverse (joinEnds Q).involutive Fin.rev_involutive)

private def cutEnds {m} (hm : 1 ≤ m) (P : SemiMeander (m + 1)) : Ends m := by
  let A := P.1
  let z := (0 : Fin (2 * (m + 1)))
  let t := tip m
  have zt : z ≠ t := (tip_ne _).symm
  have nz : A z ≠ t := by
    intro h
    have := P.2.card_eq_two_of_shared A.involutive (rainbow _).involutive zt h
      (show rainbow (m + 1) z = t from Fin.ext (by change 2 * (m + 1) - 1 = 2 * m + 1; omega))
    omega
  let a := inner (A z) (A.no_fixed z) nz
  let b := inner (A t) (fun e ↦ nz ((congrArg A e).symm.trans (A.involutive t))) (A.no_fixed t)
  have az : mid a = A z := mid_inner ..
  have bt : mid b = A t := mid_inner ..
  have za : A (mid a) = z := (congrArg A az).trans (A.involutive _)
  have tb : A (mid b) = t := (congrArg A bt).trans (A.involutive _)
  have near (i : Fin (2 * m)) : z < mid i ∧ mid i < t :=
    ⟨lt_of_le_of_ne (Fin.zero_le _) (mid_ne i).1.symm,
      lt_of_le_of_ne (Fin.le_last _) (mid_ne i).2⟩
  have lt : a < b := by
    rcases lt_trichotomy a b with h | eq | gt
    · exact h
    · exact False.elim (zt (A.involutive.injective (az.symm.trans ((congrArg mid eq).trans bt))))
    · exact False.elim (A.noncrossing z (mid b) (mid a) t (near _).1 ((mid_lt _ _).mpr gt)
        (near _).2 az.symm tb)
  let q (i) := if h : i = a ∨ i = b then i else inner (A (mid i))
    (fun e ↦ h (.inl ((mid_eq _ _).mp (A.involutive.injective (e.trans za.symm)))))
    (fun e ↦ h (.inr ((mid_eq _ _).mp (A.involutive.injective (e.trans tb.symm)))))
  have edge {i} (h : ¬ (i = a ∨ i = b)) : mid (q i) = A (mid i) := by
    simp only [q, h, ↓reduceDIte, mid_inner]
  have iff (i) : q i = i ↔ i = a ∨ i = b := by
    by_cases h : i = a ∨ i = b
    · simp [q, h]
    · exact ⟨fun e ↦ False.elim (A.no_fixed _ ((edge h).symm.trans (congrArg mid e))),
        False.elim ∘ h⟩
  have map {i j} (h : i ≠ j) (eqn : q i = j) : A (mid i) = mid j :=
    (edge (fun w ↦ h (((iff i).mpr w).symm.trans eqn))).symm.trans (congrArg mid eqn)
  refine ⟨⟨q, ?_, ?_, ?_⟩, a, b, lt, iff⟩
  · intro i
    by_cases h : i = a ∨ i = b
    · rw [(iff i).mpr h, (iff i).mpr h]
    have nonend : ¬ (q i = a ∨ q i = b) := by
      intro e
      have e' := (edge h).symm
      rcases e with k | k
      · rw [k, az] at e'
        exact (mid_ne i).1 (A.involutive.injective e')
      · rw [k, bt] at e'
        exact (mid_ne i).2 (A.involutive.injective e')
    apply (mid_eq _ _).mp
    rw [edge nonend, edge h, A.involutive]
  · intro i j k l ij jk kl e f
    exact A.noncrossing _ _ _ _ ((mid_lt _ _).mpr ij) ((mid_lt _ _).mpr jk) ((mid_lt _ _).mpr kl)
      (map (ij.trans jk).ne e) (map (jk.trans kl).ne f)
  · intro i hi j ⟨ji, ij⟩
    have pair := map (ji.trans ij).ne (rfl : q j = q j)
    rcases (iff i).mp hi with rfl | rfl
    · exact A.noncrossing z (mid j) (mid a) _ (near _).1 ((mid_lt _ _).mpr ji)
        ((mid_lt _ _).mpr ij) az.symm pair
    · exact A.noncrossing (mid j) (mid b) _ t ((mid_lt _ _).mpr ji)
        ((mid_lt _ _).mpr ij) (near _).2 pair tb

private theorem join_cut {m} (hm : 1 ≤ m) (P : SemiMeander (m + 1)) :
    joinEnds (cutEnds hm P) = P.1 := by
  let Q := cutEnds hm P
  have nz : P.1 0 ≠ tip m := by
    intro h
    have := P.2.card_eq_two_of_shared P.1.involutive (rainbow _).involutive (tip_ne m).symm h
      (show rainbow (m + 1) 0 = tip m from Fin.ext (by change 2 * (m + 1) - 1 = 2 * m + 1; omega))
    omega
  have a : mid Q.a = P.1 0 := mid_inner _ (P.1.no_fixed _) nz
  have b : mid Q.b = P.1 (tip m) := mid_inner _
    (fun e ↦ nz ((congrArg P.1.toFun e).symm.trans (P.1.involutive _))) (P.1.no_fixed _)
  apply NCMatching.ext
  funext x
  change outer Q x = _
  rcases parts x with rfl | rfl | ⟨i, rfl⟩
  · exact (outer_lo Q).trans a
  · exact (outer_hi Q).trans b
  · rw [outer_mid]
    split_ifs with ha hb
    · rw [ha, a, P.1.involutive]
    · rw [hb, b, P.1.involutive]
    · change mid (if h : i = Q.a ∨ i = Q.b then i else inner (P.1 (mid i)) _ _) = _
      simp [ha, hb, mid_inner]

private theorem Ends.ext_page {m} {Q D : Ends m} (h : Q.toPage = D.toPage) : Q = D := by
  have eqn : Q.partner = D.partner := congrArg Page.partner h
  have ff (i) : (i = Q.a ∨ i = Q.b) ↔ (i = D.a ∨ i = D.b) := by
    rw [← Q.fix_iff, ← D.fix_iff, eqn]
  have a := (ff Q.a).mp (.inl rfl)
  have b := (ff Q.b).mp (.inr rfl)
  have l1 := Q.lt
  have l2 := D.lt
  have ha : Q.a = D.a := by grind
  have hb : Q.b = D.b := by grind
  cases Q
  cases D
  congr

private theorem join_injective {m} : Function.Injective (@joinEnds m) := by
  intro Q D eqn
  have val (x) : outer Q x = outer D x := congrArg (fun A : NCMatching (m + 1) ↦ A x) eqn
  have ha := (mid_eq _ _).mp ((outer_lo Q).symm.trans ((val _).trans (outer_lo D)))
  have hb := (mid_eq _ _).mp ((outer_hi Q).symm.trans ((val _).trans (outer_hi D)))
  apply Ends.ext_page
  apply Page.ext
  funext i
  by_cases h : i = Q.a ∨ i = Q.b
  · exact ((Q.fix_iff _).mpr h).trans ((D.fix_iff _).mpr (by simpa only [← ha, ← hb] using h)).symm
  · have ne := not_or.mp h
    have e := val (mid i)
    simpa only [outer_mid, ← ha, ← hb, ne.1, ne.2, ↓reduceIte, mid_eq] using e

private noncomputable def evenDiagramEquiv (m : ℕ) (hm : 1 ≤ m) :
    Diagram (2 * m) ≃ SemiMeander (m + 1) := by
  let up (D : Diagram (2 * m)) : SemiMeander (m + 1) :=
    ⟨joinEnds (endpoints D hm), (join_connected _).mpr D.2.1⟩
  let down (P : SemiMeander (m + 1)) : Diagram (2 * m) :=
    ⟨(cutEnds hm P).toPage, (join_connected _).mp ((join_cut hm P).symm ▸ P.2),
      (cutEnds hm P).a, ((cutEnds hm P).fix_iff _).mpr (.inl rfl)⟩
  refine ⟨up, down, fun d ↦ ?_, fun p ↦ ?_⟩
  · exact Subtype.ext (congrArg Ends.toPage (join_injective (a₂ := endpoints d hm)
      (join_cut hm (up d))))
  · have e : endpoints (down p) hm = cutEnds hm p := Ends.ext_page rfl
    exact Subtype.ext ((congrArg joinEnds e).trans (join_cut hm p))

theorem halfTurn_rev {n} (i : Fin (2 * n)) :
    halfTurnPerm n i.rev = (halfTurnPerm n i).rev := by
  apply Fin.ext
  simp only [Fin.rev, halfTurnPerm_val]
  have := i.isLt
  split_ifs <;> omega

private theorem quarter_rot (m : ℕ) (i : Fin (2 * (2 * m))) :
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

end ReflectionFold

open ReflectionFold in
theorem semiMeander_s_fixed_card (m : ℕ) (hm : 2 ≤ m) :
    Fintype.card { P : SemiMeander (2 * m) //
      actReflEdge (2 * m) (actHalfTurn (2 * m) P.1) = P.1 } = semiMeanderCount (m + 1) := by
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
    rw [rotate_halfTurn, ← quarter_rot m i]
    exact (halfTurnPerm_involutive n _).symm
  let e := rotatedEquiv n m (by dsimp [n]; omega) s Fin.rev (quarter_rot m) ht
  simpa [semiMeanderCount] using Fintype.card_congr
    (flip.trans (e.trans (evenDiagramEquiv m (by omega))))

private def semiAct {n} (a : Equiv.Perm (NCMatching n)) (e : Equiv.Perm (Fin (2 * n)))
    (conj : ∀ (P : NCMatching n) i, a P i = e (P (e.symm i)))
    (comm : ∀ i, e i.rev = (e i).rev) : Equiv.Perm (SemiMeander n) :=
  a.subtypeEquiv fun P ↦ by
    have h := isOverlayConnected_conj e P (rainbow n)
    have eqn : e ∘ (rainbow n).toFun ∘ e.symm = (rainbow n).toFun := funext fun i ↦
      (comm (e.symm i)).trans (congrArg Fin.rev (e.apply_symm_apply i))
    rw [eqn] at h
    exact (show (a P).toFun = e ∘ P ∘ e.symm from funext (conj P)) ▸ h.symm

theorem semiMeanderCount_even_rec_mod_four (m : ℕ) (hm : 2 ≤ m) :
    semiMeanderCount (2 * m) ≡ (m / 2 + 1) * semiMeanderCount m + semiMeanderCount (m + 1)
      [MOD 4] := by
  let n := 2 * m
  let e := semiAct (actReflEdge n) (reflEdgePerm n) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
  let r := semiAct (actHalfTurn n) (halfTurnPerm n) (actRot_apply n n) ReflectionFold.halfTurn_rev
  have comm (P : NCMatching n) :
      actReflEdge n (actHalfTurn n P) = actHalfTurn n (actReflEdge n P) := by
    apply NCMatching.ext
    funext i
    change (actHalfTurn n P i.rev).rev = _
    rw [actHalfTurn_apply, actHalfTurn_apply, ← ReflectionFold.halfTurn_rev]
    change _ = halfTurnPerm n (P (halfTurnPerm n i).rev).rev
    rw [ReflectionFold.halfTurn_rev i]
  have h := card_mod_four_of_commuting_involutions e r
    (fun x ↦ Subtype.ext ((actReflEdge n).left_inv x.1))
    (fun x ↦ Subtype.ext (actHalfTurn_involutive n x.1)) (fun x ↦ Subtype.ext (comm x.1))
    (fun x eqn ↦ semiMeander_actReflEdge_no_fixed m hm x (congrArg Subtype.val eqn))
  rw [← semiMeander_halfTurn_fixed_card m (by omega), ← semiMeander_s_fixed_card m hm]
  simp only [semiMeanderCount, show 2 * m ≠ 0 by omega, ↓reduceIte]
  apply h.trans
  apply congrArg (· % 4)
  apply congrArg₂ Nat.add <;> exact Fintype.card_congr
    (Equiv.subtypeEquivRight fun _ ↦ Subtype.ext_iff)

end ModuloFourMeanders
