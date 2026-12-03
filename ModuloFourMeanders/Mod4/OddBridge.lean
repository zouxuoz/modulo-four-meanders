import ModuloFourMeanders.Mod4.EvenSemi

/-! # Fixed intersections and slit disks at odd order -/

namespace ModuloFourMeanders

/-- Closed pairs fixed by the half-turn followed by page swap. -/
def halfTurnSwapCount (t : ℕ) := Fintype.card
  { pq : ClosedMeander t // ClosedMeander.actHalfTurn t (pageSwap t pq) = pq }

/-- Closed pairs fixed by the shifted edge reflection. -/
def oddEdgeReflCount (t : ℕ) := Fintype.card
  { pq : ClosedMeander t // ClosedMeander.actReflOddEdge t pq = pq }

/-- Simultaneous half-turn and vertex-reflection-swap fixed pairs. -/
def xSimCount (t : ℕ) := Fintype.card
  { pq : ClosedMeander t // ClosedMeander.actHalfTurn t pq = pq ∧
    ClosedMeander.actReflVertex t (pageSwap t pq) = pq }

/-- Simultaneous shifted-reflection and half-turn-swap fixed pairs. -/
def ySimCount (t : ℕ) := Fintype.card
  { pq : ClosedMeander t // ClosedMeander.actReflOddEdge t pq = pq ∧
    ClosedMeander.actHalfTurn t (pageSwap t pq) = pq }

theorem normDisk_card_eq_exposed_add_unexposed (m : ℕ) (_hm : 1 ≤ m) :
    Fintype.card (NormDisk m) = Fintype.card (NormExposed m) + Fintype.card (NormUnexposed m) := by
  exact (Fintype.card_congr (Equiv.sumCompl (fun d : NormDisk m ↦ d.1.isExposed))).symm.trans
    Fintype.card_sum

private abbrev V {n} := ClosedMeander.actReflVertex n
private abbrev R {n} := ClosedMeander.actHalfTurn n
private abbrev T {n} := pageSwap n

private theorem vv {n} (x : ClosedMeander n) : V (V x) = x :=
  Subtype.ext (Prod.ext ((actReflVertex n).left_inv _) ((actReflVertex n).left_inv _))

private theorem rr {n} (x : ClosedMeander n) : R (R x) = x :=
  Subtype.ext (Prod.ext (actHalfTurn_involutive n _) (actHalfTurn_involutive n _))

private theorem tt {n} (x : ClosedMeander n) : T (T x) = x := rfl

private theorem vr {n} (x : ClosedMeander n) : V (R x) = R (V x) :=
  Subtype.ext (Prod.ext ((actHalfTurn_vertex_commute n _).symm)
    ((actHalfTurn_vertex_commute n _).symm))

private theorem tv {n} (x : ClosedMeander n) : T (V x) = V (T x) := rfl

private theorem tr {n} (x : ClosedMeander n) : T (R x) = R (T x) := rfl

private def onFix {α : Type*} (d f : α → α) (comm : Function.Commute d f)
    (x : { x // d x = x }) : { x // d x = x } :=
  ⟨f x.1, (comm x.1).trans (congrArg f x.2)⟩

private def intersectionEquiv {α : Type*} (d f : α → α) (comm : Function.Commute d f)
    (p : α → Prop) (iff : ∀ x, (d x = x ∧ f x = x) ↔ p x) :
    { x // onFix d f comm x = x } ≃ { x // p x } :=
  ⟨fun x ↦ ⟨x.1.1, (iff _).mp ⟨x.1.2, congrArg Subtype.val x.2⟩⟩,
    fun x ↦ ⟨⟨x.1, ((iff _).mpr x.2).1⟩, Subtype.ext ((iff _).mpr x.2).2⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩

private theorem oddSwap_mod_four (n : ℕ) (hn : 2 ≤ n) :
    Fintype.card { x : ClosedMeander n // R (V (T x)) = x } ≡ xSimCount n [MOD 4] := by
  let d (x : ClosedMeander n) := R (V (T x))
  have dt : Function.Commute d T := fun _ ↦ rfl
  have dr : Function.Commute d R := fun x ↦ by simp only [d, tr, vr, rr]
  let t := onFix d T dt
  let r := onFix d R dr
  have h := card_mod_four_of_klein_four t r (fun _ ↦ rfl) (fun x ↦ Subtype.ext (rr x.1))
    (fun _ ↦ rfl) (fun x h ↦ pageSwap_no_fixed hn x.1 (congrArg Subtype.val h)) (by
      intro x eqn
      have e : T (R x.1) = x.1 := congrArg Subtype.val eqn
      have hd : R (V (T x.1)) = x.1 := x.2
      apply ClosedMeander.actReflVertex_no_fixed hn x.1
      apply (congrArg V hd).symm.trans
      simpa only [vr, vv, tr] using e)
  apply h.trans
  apply congrArg (· % 4)
  apply Fintype.card_congr (intersectionEquiv d R dr _ _)
  intro x
  constructor
  · rintro ⟨hd, hr⟩
    exact ⟨hr, (rr _).symm.trans ((congrArg R hd).trans hr)⟩
  · rintro ⟨hr, hv⟩
    exact ⟨by simp only [d, hv, hr], hr⟩

theorem halfTurnSwapCount_even (m : ℕ) (hm : 1 ≤ m) : halfTurnSwapCount (2 * m + 1) % 2 = 0 := by
  let d (x : ClosedMeander (2 * m + 1)) := R (T x)
  have dv : Function.Commute d V := fun x ↦ by simp only [d, vr, tv]
  exact card_mod_two_of_free_involution (onFix d V dv) (fun x ↦ Subtype.ext (vv x.1))
    (fun x h ↦ ClosedMeander.actReflVertex_no_fixed (by omega) x.1 (congrArg Subtype.val h))

theorem halfTurnSwapCount_odd_mod_four_eq_ySim (m : ℕ) (hm : 1 ≤ m) :
    halfTurnSwapCount (2 * m + 1) ≡ ySimCount (2 * m + 1) [MOD 4] := by
  let d (x : ClosedMeander (2 * m + 1)) := R (T x)
  let g (x : ClosedMeander (2 * m + 1)) := R (V x)
  have dt : Function.Commute d T := fun _ ↦ rfl
  have dg : Function.Commute d g := fun x ↦ by simp only [d, g, tv, tr, vr, rr]
  let t := onFix d T dt
  let s := onFix d g dg
  have h := card_mod_four_of_klein_four t s (fun _ ↦ rfl)
    (fun x ↦ Subtype.ext (by change R (V (R (V x.1))) = x.1; simp only [vr, rr, vv]))
    (fun _ ↦ rfl) (fun x h ↦ pageSwap_no_fixed (by omega) x.1 (congrArg Subtype.val h)) (by
      intro x eqn
      have e : T (R (V x.1)) = x.1 := congrArg Subtype.val eqn
      have hd : R (T x.1) = x.1 := x.2
      apply ClosedMeander.actReflVertex_no_fixed (by omega) x.1
      apply (congrArg V hd).symm.trans
      simpa only [vr, tv, tr] using e)
  exact h.trans (congrArg (· % 4) (Fintype.card_congr (intersectionEquiv d g dg _ (fun _ ↦
    and_comm))))

theorem oddEdgeReflCount_odd_mod_four_eq_ySim (m : ℕ) (hm : 1 ≤ m) :
    oddEdgeReflCount (2 * m + 1) ≡ ySimCount (2 * m + 1) [MOD 4] := by
  let d (x : ClosedMeander (2 * m + 1)) := R (V x)
  let g (x : ClosedMeander (2 * m + 1)) := R (T x)
  have dv : Function.Commute d V := fun x ↦ by simp only [d, vr, vv]
  have dg : Function.Commute d g := fun x ↦ by simp only [d, g, tv, tr, vr, rr]
  let v := onFix d V dv
  let s := onFix d g dg
  have h := card_mod_four_of_klein_four v s (fun x ↦ Subtype.ext (vv x.1))
    (fun x ↦ Subtype.ext (by change R (T (R (T x.1))) = x.1; simp only [tr, rr, tt]))
    (fun x ↦ Subtype.ext (by change V (R (T x.1)) = R (T (V x.1)); rw [vr, tv]))
    (fun x h ↦ ClosedMeander.actReflVertex_no_fixed (by omega) x.1 (congrArg Subtype.val h)) (by
      intro x eqn
      have e : V (R (T x.1)) = x.1 := congrArg Subtype.val eqn
      have hd : R (V x.1) = x.1 := x.2
      apply pageSwap_no_fixed (by omega) x.1
      apply (congrArg T hd).symm.trans
      simpa only [vr, tv, tr] using e)
  exact h.trans (congrArg (· % 4) (Fintype.card_congr (intersectionEquiv d g dg _ (fun _ ↦
    Iff.rfl))))

theorem vertexReflCount_odd_mod_four_eq_xSim_add_ySim (m : ℕ) (hm : 1 ≤ m) :
    vertexReflCount (2 * m + 1) ≡ xSimCount (2 * m + 1) + ySimCount (2 * m + 1) [MOD 4] := by
  let n := 2 * m + 1
  let d (x : ClosedMeander n) := V (T x)
  let g (x : ClosedMeander n) := T (R x)
  have dt : Function.Commute d T := fun _ ↦ rfl
  have dr : Function.Commute d R := fun x ↦ by simp only [d, tr, vr]
  have dg : Function.Commute d g := fun x ↦ by simp only [d, g, tr, tv, vr, tt]
  let t := onFix d T dt
  let r := onFix d R dr
  have h := card_mod_four_of_commuting_involutions t r (fun _ ↦ rfl) (fun x ↦ Subtype.ext (rr x.1))
    (fun _ ↦ rfl) (fun x h ↦ pageSwap_no_fixed (n := n) (by dsimp [n]; omega) x.1
      (congrArg Subtype.val h))
  rw [vertexReflCount, ← Fintype.card_congr (vertexReflFixedEquiv _ (by omega))]
  apply h.trans
  apply congrArg (· % 4)
  apply congrArg₂ Nat.add
  · exact Fintype.card_congr (intersectionEquiv d R dr _ (fun _ ↦ and_comm))
  · apply Fintype.card_congr (intersectionEquiv d g dg _ _)
    intro x
    have transfer (h : V (T x) = x) : V x = T x := by
      simpa only [tv, tt] using congrArg T h
    constructor
    · rintro ⟨hd, hg⟩
      exact ⟨(congrArg R (transfer hd)).trans hg, hg⟩
    · rintro ⟨hv, hr⟩
      have e : V x = T x := (ClosedMeander.actHalfTurn n).injective (hv.trans hr.symm)
      exact ⟨(congrArg T e).trans (tt x), hr⟩

private theorem oddRainbow_lt {m : ℕ} {i j : Fin (2 * m + 1)} :
    oddRainbow m i < oddRainbow m j ↔ j < i := by
  simp only [Fin.lt_def, oddRainbow]
  have := i.isLt
  have := j.isLt
  omega

private def reverseDisk {m : ℕ} (d : DiskDiagram m) : DiskDiagram m := by
  let s := oddRainbow m
  have inv : Function.Involutive s := oddRainbow_involutive m
  let r : NCDefectMatching m :=
    { toFun := fun i ↦ s (d.1 (s i))
      defect := s d.1.defect
      involutive := fun i ↦ by dsimp; rw [inv, d.1.involutive, inv]
      fixed_iff := fun i ↦ by
        have h : s (d.1 (s i)) = i ↔ d.1 (s i) = s i :=
          ⟨fun e ↦ (inv _).symm.trans (congrArg s e), fun e ↦ (congrArg s e).trans (inv i)⟩
        rw [h, d.1.fixed_iff]
        exact ⟨fun e ↦ (inv i).symm.trans (congrArg s e),
          fun e ↦ (congrArg s e).trans (inv _)⟩
      noncrossing := by
        intro a b c d' hab hbc hcd hac hbd
        have back {u v} (eqn : s (d.1 (s u)) = v) : d.1 (s v) = s u := by
          rw [← eqn, inv, d.1.involutive]
        exact d.1.noncrossing _ _ _ _ (oddRainbow_lt.mpr hcd) (oddRainbow_lt.mpr hbc)
          (oddRainbow_lt.mpr hab) (back hbd) (back hac) }
  let e : Equiv.Perm (Fin (2 * m + 1)) := ⟨s, s, inv, inv⟩
  have hc := (isOverlayConnected_conj e d.1 s).mpr d.2
  have eqn : e ∘ s ∘ e.symm = s := funext fun i ↦ inv (s i)
  exact ⟨r, by rw [eqn] at hc; exact hc⟩

private theorem reverseDisk_twice {m : ℕ} (d : DiskDiagram m) :
    reverseDisk (reverseDisk d) = d := by
  apply Subtype.ext
  apply NCDefectMatching.ext
  · funext i
    change oddRainbow m (oddRainbow m (d.1 (oddRainbow m (oddRainbow m i)))) = _
    rw [oddRainbow_involutive m, oddRainbow_involutive m]
  · exact oddRainbow_involutive m _

private theorem reverseDisk_exposed {m : ℕ} (d : DiskDiagram m) (h : d.isExposed) :
    (reverseDisk d).isExposed := by
  intro a ha
  let s := oddRainbow m
  change a < s d.1.defect ∧ s d.1.defect < s (d.1 (s a)) at ha
  apply h (d.1 (s a))
  constructor
  · exact oddRainbow_lt.mp ha.2
  · rw [d.1.involutive]
    exact oddRainbow_lt.mp (show s (s a) < s d.1.defect by
      simpa only [s, oddRainbow_involutive m a] using ha.1)

private theorem reverseDisk_normalized {m : ℕ} (hm : 1 ≤ m) (d : DiskDiagram m) :
    (reverseDisk d).isNormalized ↔ ¬ d.isNormalized := by
  have hf := d.2.not_both_fixed (by omega) d.1.defect
  have hd : d.1.defect.val ≠ m := fun e ↦ hf ⟨(d.1.fixed_iff _).mpr rfl,
    (oddRainbow_fixed_iff _).mpr (Fin.ext e)⟩
  change m < 2 * m - d.1.defect.val ↔ ¬ m < d.1.defect.val
  omega

private theorem card_double {A : Type*} [Fintype A] (p : A → Prop) [DecidablePred p]
    (r : A → A) (inv : Function.Involutive r) (flip : ∀ x, p (r x) ↔ ¬ p x) :
    Fintype.card A = 2 * Fintype.card { x // p x } := by
  let e : { x // ¬ p x } ≃ { x // p x } :=
    ⟨fun x ↦ ⟨r x.1, (flip _).mpr x.2⟩, fun x ↦ ⟨r x.1, fun h ↦ (flip _).mp h x.2⟩,
      fun x ↦ Subtype.ext (inv _), fun x ↦ Subtype.ext (inv _)⟩
  rw [← Fintype.card_congr (Equiv.sumCompl p), Fintype.card_sum, Fintype.card_congr e, two_mul]

theorem diskDiagram_card_eq_two_mul_normDisk (m : ℕ) (hm : 1 ≤ m) :
    Fintype.card (DiskDiagram m) = 2 * Fintype.card (NormDisk m) :=
  card_double (fun d : DiskDiagram m ↦ d.isNormalized) reverseDisk reverseDisk_twice
    (reverseDisk_normalized hm)

theorem exposedDisk_card_eq_two_mul_normExposed (m : ℕ) (hm : 1 ≤ m) :
    Fintype.card (ExposedDisk m) = 2 * Fintype.card (NormExposed m) := by
  let p (d : ExposedDisk m) := d.1.isNormalized
  let r (d : ExposedDisk m) : ExposedDisk m := ⟨reverseDisk d.1, reverseDisk_exposed d.1 d.2⟩
  have h := card_double p r (fun x ↦ Subtype.ext (reverseDisk_twice x.1))
    (fun x ↦ reverseDisk_normalized hm x.1)
  let e : { x // p x } ≃ NormExposed m :=
    ⟨fun x ↦ ⟨⟨x.1.1, x.2⟩, x.1.2⟩, fun x ↦ ⟨⟨x.1.1, x.2⟩, x.1.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact h.trans (congrArg (2 * ·) (Fintype.card_congr e))

private theorem odd_unfold (m : ℕ) (P : NCMatching (2 * m + 1))
    (s : Fin (2 * (2 * m + 1)) → Fin (2 * (2 * m + 1))) (hs : Function.Involutive s) :
    IsOverlayConnected P (s ∘ P ∘ s) ↔ IsOverlayConnected P s := by
  classical
  let q := s ∘ P ∘ s
  have hq : Function.Involutive q := fun i ↦ by simp [q, hs _, P.involutive _]
  constructor
  · intro h x y
    induction h x y with
    | refl => exact .refl
    | tail _ step ih =>
      rcases step with rfl | rfl
      · exact ih.tail (.inl rfl)
      · exact ((ih.tail (.inr rfl)).tail (.inl rfl)).tail (.inr rfl)
  intro h
  let z : Fin (2 * (2 * m + 1)) := ⟨0, by omega⟩
  let c := OverlayPath P.toFun q z
  have reflect {x y} (w : OverlayPath P.toFun q x y) : OverlayPath P.toFun q (s x) (s y) := by
    induction w with
    | refl => exact .refl
    | tail _ step ih =>
      rcases step with rfl | rfl
      · exact ih.tail (.inr (by simp [q, hs _]))
      · exact ih.tail (.inl (hs _))
  have cover (x) : c x ∨ c (s x) := by
    induction h z x with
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
  have double := card_double c s hs flip
  have even := card_mod_two_of_free_involution (α := { x // c x })
    (fun x ↦ ⟨P x.1, x.2.tail (.inl rfl)⟩) (fun x ↦ Subtype.ext (P.involutive _))
    (fun x hx ↦ P.no_fixed _ (congrArg Subtype.val hx))
  rw [Fintype.card_fin] at double
  omega

private def oddSite (n : ℕ) := halfTurnPerm n * reflVertexPerm n

private theorem oddSite_inv (n : ℕ) : Function.Involutive (oddSite n) := by
  intro i
  change halfTurnPerm n (reflVertexPerm n (halfTurnPerm n (reflVertexPerm n i))) = i
  rw [← halfTurn_vertex_commute n, halfTurnPerm_involutive]
  exact (reflVertexPerm n).left_inv i

private theorem oddAct_apply (n : ℕ) (P : NCMatching n) (x : Fin (2 * n)) :
    actReflOddEdge n P x = oddSite n (P (oddSite n x)) := by
  change actHalfTurn n (actReflVertex n P) x = _
  rw [actHalfTurn_apply]
  change oddSite n (P (reflVertexPerm n (halfTurnPerm n x))) = _
  rw [← halfTurn_vertex_commute n]
  rfl

private theorem oddSite_rot (m : ℕ) (i : Fin (2 * (2 * m + 1))) :
    oddSite (2 * m + 1) (rotPerm (2 * m + 1) (m + 1) i) =
      rotPerm (2 * m + 1) (m + 1) (rainbow _ i) := by
  apply Fin.ext
  change (halfTurnPerm _ (reflVertexPerm _ (rotPerm _ _ i))).val = _
  rw [halfTurnPerm_val, reflVertexPerm_val, rotPerm_val, rotPerm_val]
  change (if (if _ then _ else _) < _ then _ else _) = (2 * (2 * m + 1) - (i.val + 1) +
    (m + 1)) % (2 * (2 * m + 1))
  have hi := i.isLt
  have red (u : ℕ) (hu : u < 2 * (2 * (2 * m + 1))) :
      u % (2 * (2 * m + 1)) = if u < 2 * (2 * m + 1) then u else u - 2 * (2 * m + 1) := by
    split_ifs with lt
    · exact Nat.mod_eq_of_lt lt
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  simp only [red _ (show i.val + (m + 1) < _ by omega),
    red _ (show 2 * (2 * m + 1) - (i.val + 1) + (m + 1) < _ by omega)]
  split_ifs <;> first | contradiction | omega | lia

theorem semiMeanderCount_eq_reflOddEdgeSwapCount (m : ℕ) :
    semiMeanderCount (2 * m + 1) = Fintype.card { x : ClosedMeander (2 * m + 1) //
      ClosedMeander.actReflOddEdge (2 * m + 1) (pageSwap (2 * m + 1) x) = x } := by
  let n := 2 * m + 1
  let e := rotPerm n (m + 1)
  let s := oddSite n
  let A := actReflOddEdge n
  have aa (P : NCMatching n) : A (A P) = P := by
    apply NCMatching.ext
    funext x
    simp only [A, oddAct_apply, oddSite_inv n x, oddSite_inv n (P x)]
  have rot (P : NCMatching n) :
      IsOverlayConnected P (rainbow n) ↔ IsOverlayConnected (actRot n (m + 1) P) s := by
    have h := isOverlayConnected_conj e P (rainbow n)
    have he : e ∘ (rainbow n).toFun ∘ e.symm = s := funext fun x ↦ by
      obtain ⟨i, rfl⟩ := e.surjective x
      exact (congrArg (fun j ↦ e (rainbow n j)) (e.symm_apply_apply i)).trans (oddSite_rot m i).symm
    rw [he] at h
    exact (show (actRot n (m + 1) P).toFun = e ∘ P ∘ e.symm from funext (actRot_apply _ _ P)) ▸
      h.symm
  let path := { P : NCMatching n // IsOverlayConnected P s }
  let rotate : SemiMeander n ≃ path := (actRot n (m + 1)).subtypeEquiv rot
  have conn (P : NCMatching n) : IsOverlayConnected P (A P) ↔ IsOverlayConnected P s := by
    rw [show (A P).toFun = s ∘ P ∘ s from funext (oddAct_apply n P)]
    exact odd_unfold m P s (oddSite_inv n)
  let fixed := { x : ClosedMeander n // ClosedMeander.actReflOddEdge n (pageSwap n x) = x }
  have second (x : fixed) : A x.1.1.1 = x.1.1.2 := congrArg (fun y : ClosedMeander n ↦ y.1.2) x.2
  let unfoldPair : path ≃ fixed :=
    ⟨fun P ↦ ⟨⟨(_, _), (conn P.1).mpr P.2⟩, Subtype.ext (Prod.ext (aa P.1) rfl)⟩,
      fun x ↦ ⟨x.1.1.1, (conn _).mp ((second x).symm ▸ x.1.2)⟩, fun _ ↦ rfl,
      fun x ↦ Subtype.ext (Subtype.ext (Prod.ext rfl (second x)))⟩
  simpa [semiMeanderCount, n] using Fintype.card_congr (rotate.trans unfoldPair)

theorem semiMeanderCount_odd_mod_four_eq_xSim (m : ℕ) (hm : 1 ≤ m) :
    semiMeanderCount (2 * m + 1) ≡ xSimCount (2 * m + 1) [MOD 4] := by
  rw [semiMeanderCount_eq_reflOddEdgeSwapCount]
  exact oddSwap_mod_four _ (by omega)

private def attachFun {m : ℕ} (Q : NCDefectMatching m) : Fin (2 * (m + 1)) → Fin (2 * (m + 1)) :=
  Fin.cases Q.defect.succ (fun i ↦ if i = Q.defect then 0 else (Q i).succ)

private theorem attach_zero {m : ℕ} (Q : NCDefectMatching m) : attachFun Q 0 = Q.defect.succ := rfl

private theorem attach_succ {m : ℕ} (Q : NCDefectMatching m) (i : Fin (2 * m + 1)) :
    attachFun Q i.succ = if i = Q.defect then 0 else (Q i).succ := rfl

private def attachPage {m : ℕ} (D : ExposedDisk m) : NCMatching (m + 1) := by
  let Q := D.1.1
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

private theorem refl_succ {m : ℕ} (i : Fin (2 * m + 1)) :
    reflVertexPerm (m + 1) i.succ = (oddRainbow m i).succ := by
  apply Fin.ext
  simp only [reflVertexPerm_val, Fin.val_succ, Nat.add_one_ne_zero, ↓reduceIte, oddRainbow]
  have := i.isLt
  omega

private theorem attach_connected {m : ℕ} (Q : NCDefectMatching m) :
    IsOverlayConnected (attachFun Q) (reflVertexPerm (m + 1)) ↔
      IsOverlayConnected Q (oddRainbow m) := by
  let drop : Fin (2 * (m + 1)) → Fin (2 * m + 1) := Fin.cases Q.defect id
  let s := reflVertexPerm (m + 1)
  have qp : ∀ i, drop (attachFun Q i) = Q (drop i) := by
    intro i
    refine Fin.cases ((Q.fixed_iff _).mpr rfl).symm (fun j ↦ ?_) i
    by_cases h : j = Q.defect <;> simp [drop, attach_succ, h, (Q.fixed_iff _).mpr rfl]
  constructor
  · intro h x y
    suffices project : ∀ a b, OverlayPath (attachFun Q) s a b → OverlayPath Q.toFun (oddRainbow m)
        (drop a) (drop b) from project x.succ y.succ (h _ _)
    intro a b w
    induction w with
    | refl => exact .refl
    | @tail u v _ step ih =>
      rcases step with rfl | rfl
      · exact ih.tail (.inl (qp _))
      · rcases eq_or_ne u 0 with rfl | hu
        · exact ih
        · obtain ⟨u, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hu
          exact ih.tail (.inr (congrArg drop (refl_succ u)))
  · intro h
    have lift (x y : Fin (2 * m + 1)) : OverlayPath (attachFun Q) s x.succ y.succ := by
      induction h x y with
      | refl => exact .refl
      | @tail u v _ step ih =>
        rcases step with rfl | rfl
        · by_cases eqn : u = Q.defect
          · simpa only [(Q.fixed_iff u).mpr eqn] using ih
          · exact ih.tail (.inl (by simp [attach_succ, eqn]))
        · exact ih.tail (.inr (refl_succ u).symm)
    intro x y
    have fromSite (i) : OverlayPath (attachFun Q) s (drop i).succ i := by
      refine Fin.cases (.single (.inl (by simp [drop, attach_succ]))) (fun _ ↦ .refl) i
    have toSite (i) : OverlayPath (attachFun Q) s i (drop i).succ :=
      Fin.cases (.single (.inl rfl)) (fun _ ↦ .refl) i
    exact ((toSite x).trans (lift _ _)).trans (fromSite y)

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

private def deleteDisk {m : ℕ} (P : VertexReflMeander (m + 1)) : ExposedDisk m := by
  let Q := deletePage P.1
  have hc := (attach_connected Q).mp (attach_delete P.1 ▸ P.2)
  refine ⟨⟨Q, hc⟩, ?_⟩
  intro a ha
  change a < Q.defect ∧ Q.defect < Q a at ha
  have pz : P.1 0 = Q.defect.succ := congrFun (attach_delete P.1).symm 0
  have pa : P.1 a.succ = (Q a).succ :=
    (congrFun (attach_delete P.1).symm a.succ).trans (by
      change attachFun Q a.succ = _
      simp [attach_succ, ha.1.ne])
  exact P.1.noncrossing 0 a.succ _ _ (Fin.succ_pos _) (Fin.succ_lt_succ_iff.mpr ha.1)
    (Fin.succ_lt_succ_iff.mpr ha.2) pz pa

theorem exposedDisk_card_eq_vertexReflCount (m : ℕ) (_hm : 1 ≤ m) :
    Fintype.card (ExposedDisk m) = vertexReflCount (m + 1) := by
  let up (D : ExposedDisk m) : VertexReflMeander (m + 1) :=
    ⟨attachPage D, (attach_connected D.1.1).mpr D.1.2⟩
  apply Fintype.card_congr
  refine ⟨up, deleteDisk, ?_, ?_⟩
  · intro D
    apply Subtype.ext
    apply Subtype.ext
    let Q := D.1.1
    let Q' := deletePage (up D).1
    have eqn : attachFun Q' = attachFun Q := attach_delete (up D).1
    have hx : Q'.defect = Q.defect := Fin.succ_inj.mp (congrFun eqn 0)
    apply NCDefectMatching.ext _ hx
    funext i
    by_cases h : i = Q.defect
    · exact ((Q'.fixed_iff i).mpr (h.trans hx.symm)).trans ((Q.fixed_iff i).mpr h).symm
    · have he := congrFun eqn i.succ
      simpa only [attach_succ, hx, h, ↓reduceIte, Fin.succ_inj] using he
  · intro P
    exact Subtype.ext (NCMatching.ext (attach_delete P.1))

private noncomputable def oddFoldDiskEquiv (m : ℕ) :
    ReflectionFold.Diagram (2 * m + 1) ≃ ExposedDisk m := by
  classical
  let n := 2 * m + 1
  have rev (i : Fin n) : i.rev = oddRainbow m i := by
    apply Fin.ext
    change 2 * m + 1 - (i.val + 1) = 2 * m - i.val
    omega
  have equal : @Fin.rev n = oddRainbow m := funext rev
  have unique (D : ReflectionFold.Diagram n) {i j} (hi : D.1.partner i = i)
      (hj : D.1.partner j = j) : i = j := by
    have bound := ReflectionFold.fixed_bound (show 0 < n by dsimp [n]; omega)
      D.1.partner Fin.rev D.1.inv Fin.rev_involutive D.2.1
    let center : Fin n := ⟨m, by dsimp [n]; omega⟩
    have pos : 0 < Fintype.card { x : Fin n // x.rev = x } :=
      Fintype.card_pos_iff.mpr ⟨center, (rev center).trans ((oddRainbow_fixed_iff _).mpr rfl)⟩
    let : Subsingleton { x // D.1.partner x = x } := ⟨Fintype.card_le_one_iff.mp (by omega)⟩
    exact congrArg Subtype.val (Subsingleton.elim (⟨i, hi⟩ : { x // D.1.partner x = x }) ⟨j, hj⟩)
  let up (D : ReflectionFold.Diagram n) : ExposedDisk m := by
    let x := D.2.2.choose
    have hx : D.1.partner x = x := D.2.2.choose_spec
    let Q : NCDefectMatching m := ⟨D.1.partner, x, D.1.inv,
      fun i ↦ ⟨fun hi ↦ unique D hi hx, fun e ↦ e ▸ hx⟩, D.1.nc⟩
    exact ⟨⟨Q, equal ▸ D.2.1⟩, D.1.exposed x hx⟩
  let down (d : ExposedDisk m) : ReflectionFold.Diagram n :=
    ⟨⟨d.1.1, d.1.1.involutive, d.1.1.noncrossing,
       fun i hi ↦ (d.1.1.fixed_iff i).mp hi ▸ d.2⟩,
      equal.symm ▸ d.1.2, d.1.1.defect, (d.1.1.fixed_iff _).mpr rfl⟩
  refine ⟨up, down, fun D ↦ Subtype.ext (ReflectionFold.Page.ext rfl), fun d ↦ ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  exact NCDefectMatching.ext rfl ((d.1.1.fixed_iff _).mp (down d).2.2.choose_spec)

private def yPathEquiv (m : ℕ) :
    { x : ClosedMeander (2 * m + 1) // R (V x) = x ∧ R (T x) = x } ≃
      { P : NCMatching (2 * m + 1) // Function.Commute (oddSite _) P.toFun ∧
        IsOverlayConnected P (reflVertexPerm _) } := by
  let n := 2 * m + 1
  let e := vertexReflFixedEquiv n (by dsimp [n]; omega)
  have cond (P : NCMatching n) : actReflOddEdge n P = P ↔ Function.Commute (oddSite n) P.toFun := by
    constructor
    · intro he i
      have h := congrArg (fun Q : NCMatching n ↦ Q (oddSite n i)) he
      simpa only [oddAct_apply, oddSite_inv n i] using h
    · intro h
      apply NCMatching.ext
      funext i
      rw [oddAct_apply, h, oddSite_inv]
  let source := { x : ClosedMeander n // R (V x) = x ∧ R (T x) = x }
  have vt (x : source) : V (T x.1) = x.1 := by
    have eqn := (ClosedMeander.actHalfTurn n).injective (x.2.1.trans x.2.2.symm)
    exact (congrArg T eqn).trans (tt _)
  let down (P : NCMatching n) (hc : IsOverlayConnected P (reflVertexPerm n)) :=
    (e.symm ⟨P, hc⟩).1
  have back (P : NCMatching n) (hc : IsOverlayConnected P (reflVertexPerm n))
      (hs : actReflOddEdge n P = P) :
      R (V (down P hc)) = down P hc ∧ R (T (down P hc)) = down P hc := by
    have eqn : actHalfTurn n (actReflVertex n P) = P := hs
    have other : actHalfTurn n P = actReflVertex n P :=
      (actHalfTurn_involutive n _).symm.trans (congrArg (actHalfTurn n) eqn) |>.symm
    have vv' := (actReflVertex n).left_inv P
    exact ⟨Subtype.ext (Prod.ext eqn
      ((congrArg (actHalfTurn n) vv').trans other)), Subtype.ext (Prod.ext eqn other)⟩
  exact ⟨fun x ↦ ⟨x.1.1.1, (cond _).mp (congrArg (fun y : ClosedMeander n ↦ y.1.1) x.2.1),
      (e ⟨x.1, vt x⟩).2⟩,
    fun P ↦ ⟨down P.1 P.2.2, back _ _ ((cond _).mpr P.2.1)⟩,
    fun x ↦ Subtype.ext (congrArg (fun a : { a : ClosedMeander n // V (T a) = a } ↦ a.1)
      (e.symm_apply_apply ⟨x.1, vt x⟩)), fun _ ↦ rfl⟩

private theorem vertex_rot (m : ℕ) (i : Fin (2 * (2 * m + 1))) :
    reflVertexPerm (2 * m + 1) (rotPerm (2 * m + 1) (m + 1) i) =
      rotPerm (2 * m + 1) (m + 1) (ReflectionFold.halfReflect (2 * m + 1) i) := by
  let n := 2 * m + 1
  let e := rotPerm n (m + 1)
  change _ = rotPerm n _ (halfTurnPerm n i.rev)
  rw [ReflectionFold.rotate_halfTurn]
  have h : oddSite n (e i) = e i.rev := oddSite_rot m i
  rw [← h]
  exact (halfTurnPerm_involutive n _).symm

theorem ySimCount_eq_vertexReflCount (m : ℕ) (hm : 1 ≤ m) :
    ySimCount (2 * m + 1) = vertexReflCount (m + 1) := by
  let n := 2 * m + 1
  have fold := ReflectionFold.rotatedEquiv n (m + 1) (by dsimp [n]; omega)
    (oddSite n) (reflVertexPerm n) (oddSite_rot m) (vertex_rot m)
  exact (Fintype.card_congr ((yPathEquiv m).trans (fold.trans (oddFoldDiskEquiv m)))).trans
    (exposedDisk_card_eq_vertexReflCount m hm)

theorem halfTurnSwapCount_odd_mod_four (m : ℕ) (hm : 1 ≤ m) :
    halfTurnSwapCount (2 * m + 1) ≡ closedMeanderCount (m + 1) [MOD 4] := by
  have h := halfTurnSwapCount_odd_mod_four_eq_ySim m hm
  rw [ySimCount_eq_vertexReflCount m hm] at h
  exact h.trans (closedMeanderCount_mod_four_eq_vertexReflCount _ (by omega)).symm

theorem oddEdgeReflCount_odd_mod_four (m : ℕ) (hm : 1 ≤ m) :
    oddEdgeReflCount (2 * m + 1) ≡ closedMeanderCount (m + 1) [MOD 4] := by
  have h := oddEdgeReflCount_odd_mod_four_eq_ySim m hm
  rw [ySimCount_eq_vertexReflCount m hm] at h
  exact h.trans (closedMeanderCount_mod_four_eq_vertexReflCount _ (by omega)).symm

theorem closedMeanderCount_odd_bridge_mod_four (m : ℕ) (hm : 1 ≤ m) :
    closedMeanderCount (2 * m + 1) ≡ semiMeanderCount (2 * m + 1) + closedMeanderCount (m + 1)
      [MOD 4] := by
  have h := vertexReflCount_odd_mod_four_eq_xSim_add_ySim m hm
  rw [ySimCount_eq_vertexReflCount m hm] at h
  exact ((closedMeanderCount_mod_four_eq_vertexReflCount _ (by omega)).trans h).trans
    ((semiMeanderCount_odd_mod_four_eq_xSim m hm).symm.add
      (closedMeanderCount_mod_four_eq_vertexReflCount _ (by omega)).symm)

/-! In the odd half-turn quotient a diameter becomes a defect. The other
chords switch sheets precisely when their open interval contains that defect. -/

namespace Diameter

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

private theorem connected_iff {m} (Q : NCDefectMatching m) :
    IsOverlayConnected (liftPage Q) (ReflectionFold.halfReflect (2 * m + 1)) ↔
      IsOverlayConnected Q (oddRainbow m) := by
  let n := 2 * m + 1
  let s := ReflectionFold.halfReflect n
  have base (i : Fin n) : i.rev = oddRainbow m i := by
    apply Fin.ext
    change 2 * m + 1 - (i.val + 1) = 2 * m - i.val
    omega
  have actsL (i : Fin n) : s (L i) = L i.rev := by
    apply Fin.ext
    change (halfTurnPerm n (L i).rev).val = _
    rw [halfTurnPerm_val]
    change (if 2 * n - (i.val + 1) < n then _ else 2 * n - (i.val + 1) - n) = n - (i.val + 1)
    have := i.isLt
    split_ifs <;> omega
  have actsU (i : Fin n) : s (U i) = U i.rev := by
    rw [← sl, ← sl, ← actsL]
    change halfTurnPerm n (halfTurnPerm n (L i)).rev = halfTurnPerm n (halfTurnPerm n (L i).rev)
    rw [← ReflectionFold.halfTurn_rev]
  have si : Function.Involutive s := by
    intro u
    rcases sides u with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp [actsL, actsU]
  apply isOverlayConnected_cover_iff (liftPage Q).involutive si Q.involutive
    (oddRainbow_involutive m) proj (fun i ↦ ⟨_, pl i⟩) (lift_proj Q) _ (L Q.defect)
  · intro y hy
    rcases sides y with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp only [pl, pu] at hy <;> subst i
    · exact .refl
    · exact .single (.inl (by
        change U _ = partner Q _
        simp [atL, switch, (Q.fixed_iff _).mpr rfl]))
  · intro u
    rcases sides u with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp only [actsL, actsU, pl, pu, base]

/-- Quotienting by the half-turn sends the unique diameter to the disk defect. -/
noncomputable def equiv (m : ℕ) :
    DiskDiagram m ≃ { P : NCMatching (2 * m + 1) // Function.Commute (halfTurnPerm _) P.toFun ∧
      IsOverlayConnected P (ReflectionFold.halfReflect _) } := by
  let e := Equiv.ofBijective _ (diameter_equiv_bijective m)
  let restriction := e.subtypeEquiv (p := fun Q : NCDefectMatching m ↦
    IsOverlayConnected Q (oddRainbow m))
    (q := fun P ↦ IsOverlayConnected P.1 (ReflectionFold.halfReflect _))
    (fun Q ↦ (connected_iff Q).symm)
  exact restriction.trans ⟨fun P ↦ ⟨P.1.1, P.1.2, P.2⟩, fun P ↦ ⟨⟨P.1, P.2.1⟩, P.2.2⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩

end Diameter

private def xPathEquiv (m : ℕ) :
    { x : ClosedMeander (2 * m + 1) // R x = x ∧ V (T x) = x } ≃
      { P : NCMatching (2 * m + 1) // Function.Commute (halfTurnPerm _) P.toFun ∧
        IsOverlayConnected P (reflVertexPerm _) } := by
  let n := 2 * m + 1
  let e := vertexReflFixedEquiv n (by dsimp [n]; omega)
  have cond (P : NCMatching n) :
      actHalfTurn n P = P ↔ Function.Commute (halfTurnPerm n) P.toFun := by
    constructor
    · intro he i
      have h := congrArg (fun A : NCMatching n ↦ A (halfTurnPerm n i)) he
      simpa only [actHalfTurn_apply, halfTurnPerm_involutive n i] using h
    · intro h
      exact NCMatching.ext (funext fun i ↦ (actHalfTurn_apply n P i).trans
        ((h _).trans (congrArg P.toFun (halfTurnPerm_involutive n i))))
  exact
    { toFun := fun x ↦ ⟨x.1.1.1, (cond _).mp (congrArg (fun y : ClosedMeander n ↦ y.1.1) x.2.1),
        (e ⟨x.1, x.2.2⟩).2⟩
      invFun := fun P ↦
        let x := e.symm ⟨P.1, P.2.2⟩
        let h := (cond _).mpr P.2.1
        ⟨x.1, Subtype.ext (Prod.ext h ((actHalfTurn_vertex_commute n P.1).trans
          (congrArg (actReflVertex n) h))), x.2⟩
      left_inv := fun x ↦ Subtype.ext (congrArg
        (fun a : { a : ClosedMeander n // V (T a) = a } ↦ a.1) (e.symm_apply_apply ⟨x.1, x.2.2⟩))
      right_inv := fun _ ↦ rfl }

theorem xSimCount_eq_diskDiagram_card (m : ℕ) (_hm : 1 ≤ m) :
    xSimCount (2 * m + 1) = Fintype.card (DiskDiagram m) := by
  let n := 2 * m + 1
  let e := rotPerm n (m + 1)
  let A := actRot n (m + 1)
  let r := halfTurnPerm n
  let t := ReflectionFold.halfReflect n
  let v := reflVertexPerm n
  have er (i) : e (r i) = r (e i) := ReflectionFold.rotate_halfTurn n (m + 1) i
  have act (P : NCMatching n) (i) : A P (e i) = e (P i) := by
    simpa only [A, e, Equiv.symm_apply_apply] using actRot_apply n (m + 1) P (e i)
  let rotate := A.subtypeEquiv (p := fun P : NCMatching n ↦ Function.Commute r P.toFun ∧
    IsOverlayConnected P t) (q := fun P : NCMatching n ↦ Function.Commute r P.toFun ∧
    IsOverlayConnected P v) (by
      intro P
      apply and_congr
      · constructor
        · intro h x
          obtain ⟨i, rfl⟩ := e.surjective x
          rw [act, ← er, ← er, act, h]
        · intro h i
          apply e.injective
          have eqn := h (e i)
          rwa [act, ← er, ← er, act] at eqn
      · have h := isOverlayConnected_conj e P t
        have he : e ∘ t ∘ e.symm = v := funext fun i ↦ by
          obtain ⟨i, rfl⟩ := e.surjective i
          simpa only [Function.comp_apply, Equiv.symm_apply_apply] using (vertex_rot m i).symm
        rw [he] at h
        exact (show (A P).toFun = e ∘ P ∘ e.symm from funext (actRot_apply n (m + 1) P)) ▸ h.symm)
  exact Fintype.card_congr ((xPathEquiv m).trans (rotate.symm.trans (Diameter.equiv m).symm))

theorem semiMeanderCount_odd_mod_four_eq_two_mul_normDisk (m : ℕ) (hm : 1 ≤ m) :
    semiMeanderCount (2 * m + 1) ≡ 2 * Fintype.card (NormDisk m) [MOD 4] := by
  rw [← diskDiagram_card_eq_two_mul_normDisk m hm, ← xSimCount_eq_diskDiagram_card m hm]
  exact semiMeanderCount_odd_mod_four_eq_xSim m hm

theorem closedMeanderCount_odd_mod_four_eq_two_mul_normUnexposed (m : ℕ) (hm : 1 ≤ m) :
    closedMeanderCount (2 * m + 1) ≡ 2 * Fintype.card (NormUnexposed m) [MOD 4] := by
  have bridge := closedMeanderCount_odd_bridge_mod_four m hm
  have semi := semiMeanderCount_odd_mod_four_eq_two_mul_normDisk m hm
  have closed := closedMeanderCount_mod_four_eq_vertexReflCount (m + 1) (by omega)
  rw [← exposedDisk_card_eq_vertexReflCount m hm,
    exposedDisk_card_eq_two_mul_normExposed m hm] at closed
  rw [normDisk_card_eq_exposed_add_unexposed m hm] at semi
  apply (bridge.trans (semi.add closed)).trans
  unfold Nat.ModEq
  omega

end ModuloFourMeanders
