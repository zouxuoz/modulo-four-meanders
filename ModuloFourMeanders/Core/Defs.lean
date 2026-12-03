import Mathlib.Data.Fintype.Pi
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Order.Interval.Finset.Fin

/-! # Noncrossing matchings and connected overlays -/

namespace ModuloFourMeanders

variable {n m : ℕ}

/-- A fixed-point-free involution whose chords do not cross in the cyclic order. -/
@[ext]
structure NCMatching (n : ℕ) where
  /-- The partner site on the matched chord. -/
  toFun : Fin (2 * n) → Fin (2 * n)
  involutive : Function.Involutive toFun
  no_fixed : ∀ i, toFun i ≠ i
  noncrossing : ∀ a b c d, a < b → b < c → c < d → toFun a = c → toFun b ≠ d
  deriving DecidableEq

instance : CoeFun (NCMatching n) (fun _ ↦ Fin (2 * n) → Fin (2 * n)) := ⟨(·.toFun)⟩

instance : Fintype (NCMatching n) :=
  Fintype.ofEquiv { f : Fin (2 * n) → Fin (2 * n) //
    (∀ i, f (f i) = i) ∧ (∀ i, f i ≠ i) ∧
      ∀ a b c d, a < b → b < c → c < d → f a = c → f b ≠ d }
    ⟨fun ⟨f, h⟩ ↦ ⟨f, h.1, h.2.1, h.2.2⟩,
     fun P ↦ ⟨P, P.involutive, P.no_fixed, P.noncrossing⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- The chord partner permutation. -/
def NCMatching.toPerm (P : NCMatching n) : Equiv.Perm (Fin (2 * n)) :=
  ⟨P, P, P.involutive, P.involutive⟩

instance : Coe (NCMatching n) (Equiv.Perm (Fin (2 * n))) := ⟨NCMatching.toPerm⟩

/-- A finite set paired by a free involution has even cardinality. -/
theorem card_mod_two_of_free_involution {α : Type*} [Fintype α] (f : α → α)
    (hf : Function.Involutive f) (hfree : ∀ x, f x ≠ x) : Fintype.card α % 2 = 0 := by
  classical
  let σ : Equiv.Perm α := ⟨f, f, hf, hf⟩
  have hpow : σ ^ (2 ^ 1) = 1 := by ext x; exact hf x
  by_contra h
  obtain ⟨x, hx⟩ := Equiv.Perm.exists_fixed_point_of_prime
    (p := 2) (n := 1) (σ := σ) (fun hd ↦ h (Nat.mod_eq_zero_of_dvd hd)) hpow
  exact hfree x hx

/-- A chord confines the partners of all sites strictly between its endpoints. -/
theorem NCMatching.inside (P : NCMatching n) {a i : Fin (2 * n)}
    (ha : a < i) (hi : i < P a) : a < P i ∧ P i < P a := by
  have hinj := P.involutive.injective
  have h₁ : P i ≠ a := fun h ↦ (ne_of_lt hi) (by rw [← h, P.involutive])
  have h₂ : P i ≠ P a := fun h ↦ ha.ne' (hinj h)
  constructor
  · by_contra! h
    exact P.noncrossing (P i) a i (P a) (lt_of_le_of_ne h h₁) ha hi (P.involutive i) rfl
  · by_contra! h
    exact P.noncrossing a i (P a) (P i) ha hi (lt_of_le_of_ne h h₂.symm) rfl rfl

/-- Each chord joins sites of opposite parity. -/
theorem NCMatching.parity_ne (P : NCMatching n) (i : Fin (2 * n)) :
    (P i).val % 2 ≠ i.val % 2 := by
  suffices h : ∀ a, a < P a → (P a).val % 2 ≠ a.val % 2 by
    rcases lt_or_gt_of_ne (P.no_fixed i) with hi | hi
    · have he := (h (P i) (by rwa [P.involutive])).symm
      rwa [P.involutive i] at he
    · exact h i hi
  intro a ha
  let s := Finset.Ioo a (P a)
  let f (x : s) : s := ⟨P x, Finset.mem_Ioo.mpr
    (P.inside (Finset.mem_Ioo.mp x.2).1 (Finset.mem_Ioo.mp x.2).2)⟩
  have h := card_mod_two_of_free_involution f (fun x ↦ Subtype.ext (P.involutive x))
    (fun x hx ↦ P.no_fixed x (congrArg Subtype.val hx))
  simp only [Fintype.card_coe, s, Fin.card_Ioo] at h
  change a.val < (P a).val at ha
  omega

/-- A nonempty matching has a chord between consecutive sites in the linear order. -/
theorem NCMatching.exists_linear_adjacent_chord (P : NCMatching n) (hn : 1 ≤ n) :
    ∃ a, a.val + 1 = (P a).val := by
  let rec descend (a : Fin (2 * n)) (ha : a < P a) : ∃ b, b.val + 1 = (P b).val := by
    change a.val < (P a).val at ha
    by_cases he : a.val + 1 = (P a).val
    · exact ⟨a, he⟩
    let i : Fin (2 * n) := ⟨a.val + 1, by have := (P a).isLt; omega⟩
    have hai : a < i := Nat.lt_succ_self _
    have hpar : i < P a := by change a.val + 1 < (P a).val; omega
    have ⟨hl, hr⟩ := P.inside hai hpar
    have hlt : i < P i := by
      have hne := P.no_fixed i
      change a.val < (P i).val at hl
      apply lt_of_le_of_ne _ hne.symm
      exact hl
    exact descend i hlt
  termination_by (P a).val - a.val
  decreasing_by
    change (P i).val < (P a).val at hr
    change (P i).val - (a.val + 1) < (P a).val - a.val
    omega
  let a : Fin (2 * n) := ⟨0, by omega⟩
  exact descend a (lt_of_le_of_ne (Nat.zero_le _) (P.no_fixed a).symm)

/-- The linear adjacent chord is also adjacent in cyclic order. -/
theorem NCMatching.exists_adjacent_chord (P : NCMatching n) (hn : 1 ≤ n) :
    ∃ i, P i = ⟨(i.val + 1) % (2 * n), Nat.mod_lt _ (by omega)⟩ := by
  obtain ⟨i, hi⟩ := P.exists_linear_adjacent_chord hn
  exact ⟨i, Fin.ext (by rw [hi]; exact (Nat.mod_eq_of_lt (P i).isLt).symm)⟩

/-- A noncrossing involution with one marked fixed site. -/
@[ext]
structure NCDefectMatching (m : ℕ) where
  /-- The partner map, fixing the defect. -/
  toFun : Fin (2 * m + 1) → Fin (2 * m + 1)
  /-- The unique unmatched site. -/
  defect : Fin (2 * m + 1)
  involutive : Function.Involutive toFun
  fixed_iff : ∀ i, toFun i = i ↔ i = defect
  noncrossing : ∀ a b c d, a < b → b < c → c < d → toFun a = c → toFun b ≠ d
  deriving DecidableEq

instance : CoeFun (NCDefectMatching m) (fun _ ↦ Fin (2 * m + 1) → Fin (2 * m + 1)) :=
  ⟨(·.toFun)⟩

instance : Fintype (NCDefectMatching m) :=
  Fintype.ofEquiv { fd : (Fin (2 * m + 1) → Fin (2 * m + 1)) × Fin (2 * m + 1) //
    (∀ i, fd.1 (fd.1 i) = i) ∧ (∀ i, fd.1 i = i ↔ i = fd.2) ∧
      ∀ a b c d, a < b → b < c → c < d → fd.1 a = c → fd.1 b ≠ d }
    ⟨fun ⟨fd, h⟩ ↦ ⟨fd.1, fd.2, h.1, h.2.1, h.2.2⟩,
     fun Q ↦ ⟨(Q, Q.defect), Q.involutive, Q.fixed_iff, Q.noncrossing⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Every vertex is reachable by following partners on the two pages. -/
def IsOverlayConnected {α : Type*} (f g : α → α) : Prop :=
  ∀ x y, Relation.ReflTransGen (fun u v ↦ v = f u ∨ v = g u) x y

private theorem overlay_closed {α : Type*} {f g : α → α} {s : α → Prop}
    (hs : ∀ u, s u → s (f u) ∧ s (g u)) {x y : α} (hx : s x)
    (h : Relation.ReflTransGen (fun u v ↦ v = f u ∨ v = g u) x y) : s y := by
  induction h with
  | refl => exact hx
  | tail _ step ih =>
    rcases step with rfl | rfl
    · exact (hs _ ih).1
    · exact (hs _ ih).2

instance {α : Type*} [Fintype α] [DecidableEq α] (f g : α → α) :
    Decidable (IsOverlayConnected f g) :=
  decidable_of_iff (∀ s : Finset α, (∀ u ∈ s, f u ∈ s ∧ g u ∈ s) →
    ∀ x ∈ s, ∀ y, y ∈ s) (by
    classical
    constructor
    · intro h x y
      let r := Relation.ReflTransGen (fun u v ↦ v = f u ∨ v = g u) x
      let s := Finset.univ.filter r
      have hs (u) : u ∈ s ↔ r u := by simp [s]
      apply (hs y).1
      apply h s _ x ((hs x).2 .refl)
      intro u hu
      exact ⟨(hs _).2 (((hs u).1 hu).tail (.inl rfl)),
        (hs _).2 (((hs u).1 hu).tail (.inr rfl))⟩
    · intro h s hs x hx y
      exact overlay_closed hs hx (h x y))

theorem IsOverlayConnected.symm {α : Type*} {f g : α → α} (h : IsOverlayConnected f g) :
    IsOverlayConnected g f := fun x y ↦ Relation.ReflTransGen.mono (fun _ _ ↦ Or.symm) _ _ (h x y)

private theorem overlay_map {α β : Type*} {f g : α → α} {f' g' : β → β} (e : α → β)
    (hf : ∀ x, e (f x) = f' (e x)) (hg : ∀ x, e (g x) = g' (e x)) {x y : α}
    (h : Relation.ReflTransGen (fun u v ↦ v = f u ∨ v = g u) x y) :
    Relation.ReflTransGen (fun u v ↦ v = f' u ∨ v = g' u) (e x) (e y) := by
  induction h with
  | refl => exact .refl
  | tail _ step ih =>
    rcases step with rfl | rfl
    · exact ih.tail (.inl (hf _))
    · exact ih.tail (.inr (hg _))

/-- Relabeling both pages preserves connectivity. -/
theorem isOverlayConnected_conj {α β : Type*} (e : α ≃ β) (f g : α → α) :
    IsOverlayConnected (e ∘ f ∘ e.symm) (e ∘ g ∘ e.symm) ↔ IsOverlayConnected f g := by
  constructor
  · intro h x y
    simpa using overlay_map e.symm (f' := f) (g' := g) (fun _ ↦ by simp) (fun _ ↦ by simp)
      (h (e x) (e y))
  · intro h x y
    simpa using overlay_map e (f' := e ∘ f ∘ e.symm) (g' := e ∘ g ∘ e.symm)
      (fun _ ↦ by simp) (fun _ ↦ by simp) (h (e.symm x) (e.symm y))

/-- A common fixed vertex cannot belong to a connected overlay with at least two sites. -/
theorem IsOverlayConnected.not_both_fixed {k : ℕ} {f g : Fin k → Fin k}
    (h : IsOverlayConnected f g) (hk : 2 ≤ k) (x : Fin k) : ¬ (f x = x ∧ g x = x) := by
  rintro ⟨hf, hg⟩
  have hall (y) : y = x :=
    overlay_closed (s := (· = x)) (fun _ he ↦ he.symm ▸ ⟨hf, hg⟩) rfl (h x y)
  have := (hall ⟨0, by omega⟩).trans (hall ⟨1, by omega⟩).symm
  exact Nat.zero_ne_one (congrArg Fin.val this)

/-- A shared chord exhausts a connected overlay. -/
theorem IsOverlayConnected.card_eq_two_of_shared {k : ℕ} {f g : Fin k → Fin k}
    (h : IsOverlayConnected f g) (hf : Function.Involutive f) (hg : Function.Involutive g)
    {a b : Fin k} (hne : a ≠ b) (hfa : f a = b) (hga : g a = b) : k = 2 := by
  have hall (y) : y = a ∨ y = b := by
    apply overlay_closed (s := fun u ↦ u = a ∨ u = b) _ (.inl rfl) (h a y)
    rintro _ (rfl | rfl)
    · exact ⟨.inr hfa, .inr hga⟩
    · exact ⟨.inl (hfa ▸ hf a), .inl (hga ▸ hg a)⟩
  have he : (Finset.univ : Finset (Fin k)) = {a, b} := by ext y; simp [hall y]
  simpa [hne] using congrArg Finset.card he

/-- The nested matching obtained by reversing the linear order. -/
def rainbow (n : ℕ) : NCMatching n where
  toFun := Fin.rev
  involutive := Fin.rev_involutive
  no_fixed i h := by have := congrArg Fin.val h; simp [Fin.rev] at this; omega
  noncrossing a b c d hab _ hcd hac hbd := by
    rw [← hac, ← hbd] at hcd
    exact (Fin.rev_lt_rev.mpr hab).asymm hcd

/-- An ordered connected pair of matchings. -/
def ClosedMeander (n : ℕ) := { pq : NCMatching n × NCMatching n // IsOverlayConnected pq.1 pq.2 }
  deriving Fintype, DecidableEq

/-- Closed meanders, with the empty order counted as zero. -/
def closedMeanderCount (n : ℕ) : ℕ := if n = 0 then 0 else Fintype.card (ClosedMeander n)

/-- A matching connected to the rainbow page. -/
def SemiMeander (n : ℕ) := { P : NCMatching n // IsOverlayConnected P (rainbow n) }
  deriving Fintype, DecidableEq

/-- Semi-meanders, with the empty order counted as zero. -/
def semiMeanderCount (n : ℕ) : ℕ := if n = 0 then 0 else Fintype.card (SemiMeander n)

/-- Order reversal on an odd number of sites. -/
def oddRainbow (m : ℕ) (i : Fin (2 * m + 1)) : Fin (2 * m + 1) := ⟨2 * m - i.val, by omega⟩

theorem oddRainbow_involutive (m : ℕ) : Function.Involutive (oddRainbow m) := by
  intro i
  apply Fin.ext
  simp [oddRainbow]
  omega

theorem oddRainbow_fixed_iff (i : Fin (2 * m + 1)) :
    oddRainbow m i = i ↔ i = ⟨m, by omega⟩ := by
  simp only [Fin.ext_iff, oddRainbow]
  omega

/-- A one-defect page connected to the odd rainbow. -/
def DiskDiagram (m : ℕ) := { Q : NCDefectMatching m // IsOverlayConnected Q (oddRainbow m) }
  deriving Fintype, DecidableEq

/-- A disk whose defect lies to the right of the midpoint. -/
def DiskDiagram.isNormalized (d : DiskDiagram m) : Prop := m < d.1.defect.val

instance (d : DiskDiagram m) : Decidable d.isNormalized := inferInstanceAs (Decidable (_ < _))

/-- A normalized slit disk. -/
def NormDisk (m : ℕ) := { d : DiskDiagram m // d.isNormalized }
  deriving Fintype, DecidableEq

/-- No chord covers the defect. -/
def DiskDiagram.isExposed (d : DiskDiagram m) : Prop :=
  ∀ a, ¬ (a < d.1.defect ∧ d.1.defect < d.1 a)

instance (d : DiskDiagram m) : Decidable d.isExposed := by
  unfold DiskDiagram.isExposed
  infer_instance

/-- A slit disk with an exposed defect. -/
def ExposedDisk (m : ℕ) := { d : DiskDiagram m // d.isExposed }
  deriving Fintype, DecidableEq

/-- A normalized disk with an exposed defect. -/
def NormExposed (m : ℕ) := { d : NormDisk m // d.1.isExposed }
  deriving Fintype, DecidableEq

/-- A normalized disk with a covered defect. -/
def NormUnexposed (m : ℕ) := { d : NormDisk m // ¬ d.1.isExposed }
  deriving Fintype, DecidableEq

/-- A chord not covered by another chord. -/
def NCDefectMatching.isExteriorArch (Q : NCDefectMatching m) (p q : Fin (2 * m + 1)) : Prop :=
  p < q ∧ Q p = q ∧ ∀ a, a < p → ¬ (q < Q a)

instance (Q : NCDefectMatching m) (p q : Fin (2 * m + 1)) : Decidable (Q.isExteriorArch p q) := by
  unfold NCDefectMatching.isExteriorArch
  infer_instance

/-- A normalized disk marked at an exterior arch that does not cover the defect. -/
def MarkedDiagram (m : ℕ) := { de : NormDisk m × Fin (2 * m + 1) //
  let d := de.1.1.1
  let p := de.2
  d.isExteriorArch p (d p) ∧ ¬ (p < d.defect ∧ d.defect < d p) }
  deriving Fintype, DecidableEq

/-- Test whether a natural number has a single set bit. -/
def isPowTwo (n : ℕ) : Bool := decide (n = 2 ^ n.log2)

theorem isPowTwo_iff (n : ℕ) : isPowTwo n = true ↔ ∃ a : ℕ, n = 2 ^ a := by
  simp only [isPowTwo, decide_eq_true_eq]
  exact ⟨fun h ↦ ⟨_, h⟩, fun ⟨a, ha⟩ ↦ by simp [ha, Nat.log2_two_pow]⟩

/-- Remove trailing zero bits, returning zero on the empty bit string. -/
def oddPart (n : ℕ) : ℕ :=
  if h : n = 0 ∨ n % 2 = 1 then n else oddPart (n / 2)
termination_by n
decreasing_by omega

@[simp] theorem oddPart_zero : oddPart 0 = 0 := by rw [oddPart]; decide

@[simp] theorem oddPart_two_mul (n : ℕ) : oddPart (2 * n) = oddPart n := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [oddPart]
    simp [hn]

@[simp] theorem oddPart_two_mul_add_one (n : ℕ) : oddPart (2 * n + 1) = 2 * n + 1 := by
  rw [oddPart]
  simp

theorem oddPart_odd {n : ℕ} (hn : n ≠ 0) : oddPart n % 2 = 1 := by
  rw [oddPart]
  split
  · omega
  · exact oddPart_odd (by omega)
termination_by n
decreasing_by omega

theorem eq_pow_two_mul_oddPart {n : ℕ} (_hn : n ≠ 0) : ∃ a : ℕ, n = 2 ^ a * oddPart n := by
  rw [oddPart]
  split
  · exact ⟨0, by simp⟩
  · obtain ⟨a, ha⟩ := eq_pow_two_mul_oddPart (n := n / 2) (by omega)
    exact ⟨a + 1, by rw [pow_succ, Nat.mul_right_comm, ← ha]; omega⟩
termination_by n
decreasing_by omega

/-- Test whether the odd part is a nonempty string of one bits. -/
def mersenneOddPart (j : ℕ) : Bool := decide (j ≠ 0) && isPowTwo (oddPart j + 1)

@[simp] theorem mersenneOddPart_zero : mersenneOddPart 0 = false := by decide

@[simp] theorem mersenneOddPart_two_mul (j : ℕ) : mersenneOddPart (2 * j) = mersenneOddPart j := by
  simp [mersenneOddPart]

/-- On an odd input only the power-of-two test on its successor remains. -/
theorem mersenneOddPart_two_mul_sub_one {j : ℕ} (hj : 0 < j) :
    mersenneOddPart (2 * j - 1) = isPowTwo j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have he : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  apply Bool.eq_iff_iff.mpr
  simp only [he, mersenneOddPart, Nat.succ_ne_zero, ne_eq, not_false_eq_true, decide_true,
    Bool.true_and, oddPart_two_mul_add_one, isPowTwo_iff]
  constructor
  · rintro ⟨a, ha⟩
    cases a with
    | zero => simp at ha
    | succ a => exact ⟨a, by rw [pow_succ] at ha; omega⟩
  · rintro ⟨a, ha⟩
    exact ⟨a + 1, by rw [pow_succ, ← ha]; omega⟩

theorem mersenneOddPart_iff (j : ℕ) :
    mersenneOddPart j = true ↔ ∃ a r : ℕ, 1 ≤ r ∧ j = 2 ^ a * (2 ^ r - 1) := by
  simp only [mersenneOddPart, Bool.and_eq_true, decide_eq_true_eq, isPowTwo_iff]
  constructor
  · rintro ⟨hj, r, hr⟩
    obtain ⟨a, ha⟩ := eq_pow_two_mul_oddPart hj
    have ho := oddPart_odd hj
    refine ⟨a, r, ?_, by simpa [← hr] using ha⟩
    cases r with
    | zero => simp at hr; omega
    | succ r => omega
  · rintro ⟨a, r, hr, rfl⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    have hp : 0 < 2 ^ k := Nat.two_pow_pos _
    have he : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by rw [pow_succ]; omega
    have strip (b t : ℕ) : oddPart (2 ^ b * t) = oddPart t := by
      induction b with
      | zero => simp
      | succ b ih => rw [pow_succ', Nat.mul_assoc, oddPart_two_mul, ih]
    refine ⟨Nat.mul_ne_zero (Nat.two_pow_pos _).ne' (by omega), k + 1, ?_⟩
    rw [strip, he, oddPart_two_mul_add_one, pow_succ]
    omega

/-- Closed-meander residue evaluator modulo four. -/
def closedMod4Formula (n : ℕ) : ℕ :=
  if n = 1 then 1 else if n % 2 = 0 then 2 * (isPowTwo n).toNat
  else if n / 2 % 4 < 2 then 2 * (mersenneOddPart (n / 8)).toNat
  else if n / 2 % 4 = 2 then 2 * (isPowTwo (n / 8 + 1)).toNat else 0

/-- An exterior arch of a noncrossing matching: a chord not enclosed by any other chord. -/
def NCMatching.isExteriorArch (P : NCMatching n) (p q : Fin (2 * n)) : Prop :=
  p < q ∧ P p = q ∧ ∀ a, a < p → ¬ (q < P a)

instance (P : NCMatching n) (p q : Fin (2 * n)) : Decidable (P.isExteriorArch p q) := by
  unfold NCMatching.isExteriorArch
  infer_instance

/-- A noncrossing involution on `Fin N` whose unmatched (fixed) sites are all exposed
(not enclosed by any chord). -/
@[ext]
structure NCPartialMatching (N : ℕ) where
  /-- The partner map, fixing unmatched sites. -/
  toFun : Fin N → Fin N
  involutive : Function.Involutive toFun
  noncrossing : ∀ a b c d, a < b → b < c → c < d → toFun a = c → toFun b ≠ d
  exposed_fixed : ∀ a x, a < x → x < toFun a → toFun x ≠ x
  deriving DecidableEq

instance {N : ℕ} : CoeFun (NCPartialMatching N) (fun _ ↦ Fin N → Fin N) := ⟨(·.toFun)⟩

instance {N : ℕ} : Fintype (NCPartialMatching N) :=
  Fintype.ofEquiv { f : Fin N → Fin N //
    (∀ i, f (f i) = i) ∧
      (∀ a b c d, a < b → b < c → c < d → f a = c → f b ≠ d) ∧
      (∀ a x, a < x → x < f a → f x ≠ x) }
    ⟨fun ⟨f, h⟩ ↦ ⟨f, h.1, h.2.1, h.2.2⟩,
     fun P ↦ ⟨P, P.involutive, P.noncrossing, P.exposed_fixed⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- The number of exposed unmatched sites (defects) in a partial noncrossing matching. -/
def NCPartialMatching.defectCount {N : ℕ} (P : NCPartialMatching N) : ℕ :=
  (Finset.univ.filter fun i : Fin N ↦ P i = i).card

/-- An open meander of crossing order `N`: a connected pair of noncrossing partial matchings on
`Fin N` with two exposed ends in total (one upper and one lower when `N` is odd; zero upper and
two lower when `N` is even). -/
def OpenMeander (N : ℕ) :=
  { pq : NCPartialMatching N × NCPartialMatching N //
    pq.1.defectCount = N % 2 ∧ pq.2.defectCount = 2 - N % 2 ∧
      IsOverlayConnected pq.1 pq.2 }
  deriving Fintype, DecidableEq

/-- Open meanders of crossing order `N` (OEIS A005316), with order zero counted as zero. -/
def openMeanderCount (N : ℕ) : ℕ := if N = 0 then 0 else Fintype.card (OpenMeander N)

/-- Semi-meander residue evaluator modulo four. -/
def semiMod4Formula (n : ℕ) : ℕ :=
  if n < 7 then
    if n = 1 ∨ n = 2 then 1 else if n = 3 ∨ n = 5 then 2 else 0
  else match n % 8 with
    | 0 => 2 * (isPowTwo n).toNat
    | 1 => 0
    | 2 => 2 * (isPowTwo (n - 2)).toNat
    | 7 => 2 * (isPowTwo (n + 1)).toNat
    | _ => 2 * (mersenneOddPart (n / 8)).toNat

/-- Open-meander residue evaluator modulo four, covering all four crossing classes modulo 4. -/
def openMod4Formula (n : ℕ) : ℕ :=
  if n = 0 then 0
  else if n % 2 = 1 then closedMod4Formula ((n + 1) / 2)
  else if (n / 2) % 2 = 1 then
    let m := n / 2
    if m = 1 then 1
    else (closedMod4Formula m + 2 * (isPowTwo (m + 1)).toNat) % 4
  else
    let h := n / 4
    let t := oddPart h
    let high : Bool :=
      (decide (t = 1 ∧ h ≠ 2)) ^^
      (decide (t % 4 = 1) && mersenneOddPart (t / 4)) ^^
      (decide (t = h ∧ 3 ≤ t) && isPowTwo (t + 1))
    (isPowTwo h).toNat + 2 * high.toNat

end ModuloFourMeanders
