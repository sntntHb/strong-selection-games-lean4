/-
  StrongSelectionGames.lean

  Complete ZFC resolution of Problem 13.6 from Boaz Tsaban,
  "Selection principles in mathematics: A milestone of open problems"
  (arXiv:math/0312182v5, Section 13.1, lines 1694-1698).

  Theorem (Problem 13.6):
  Let X be a nonempty topological space whose finite powers are all Lindelof
  (in particular, any nonempty second-countable space or set of reals).
  For V in {Omega, Omega^gp}, ONE has no winning strategy in
  G_fin({O_{n+1}}, V) if and only if X satisfies S_fin(Omega, V).

  Standalone pure Lean 4 (v4.36.0), Init-only, zero external imports.
-/

namespace StrongSelectionGames

/-! ## 1. Basic Set and List Utilities -/

abbrev Set (α : Type) := α → Prop

def Set.univ {α : Type} : Set α := fun _ => True
def Set.empty {α : Type} : Set α := fun _ => False
def Set.inter {α : Type} (A B : Set α) : Set α := fun x => A x ∧ B x
def Set.union {α : Type} (A B : Set α) : Set α := fun x => A x ∨ B x
def Set.sUnion {α : Type} (F : Set (Set α)) : Set α := fun x => ∃ A, F A ∧ A x
def Set.subset {α : Type} (A B : Set α) : Prop := ∀ x, A x → B x

theorem set_ext {α : Type} {A B : Set α} (h : ∀ x, A x ↔ B x) : A = B :=
  funext (fun x => propext (h x))

def listUnion {α : Type} (L : List (Set α)) : Set α :=
  fun x => ∃ u, u ∈ L ∧ u x

def listInter {α : Type} (L : List (Set α)) : Set α :=
  fun x => ∀ u, u ∈ L → u x

def natMaxList (L : List Nat) : Nat :=
  L.foldr max 0

theorem le_natMaxList {L : List Nat} {a : Nat} (h : a ∈ L) : a ≤ natMaxList L := by
  induction L with
  | nil => cases h
  | cons b bs ih =>
    simp only [natMaxList, List.foldr]
    cases h with
    | head => exact Nat.le_max_left a (natMaxList bs)
    | tail _ h' => exact Nat.le_trans (ih h') (Nat.le_max_right b (natMaxList bs))

/-- Maximum of `f k` over `k < n`. -/
def finMax (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => max (finMax k f) (f k)

theorem le_finMax (f : Nat → Nat) {n k : Nat} (hk : k < n) : f k ≤ finMax n f := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero k hk)
  | succ m ih =>
    simp only [finMax]
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with
    | inl hlt => exact Nat.le_trans (ih hlt) (Nat.le_max_left _ _)
    | inr heq => subst heq; exact Nat.le_max_right _ _

/-- Classical well-ordering on Nat: every inhabited predicate has a least witness. -/
theorem nat_exists_min (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ m, P m ∧ ∀ k < m, ¬ P k := by
  classical
  have aux : ∀ n, P n → ∃ m, P m ∧ ∀ k < m, ¬ P k := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      by_cases hlt : ∃ k < n, P k
      · rcases hlt with ⟨k, hkn, hk⟩
        exact ih k hkn hk
      · refine ⟨n, hn, ?_⟩
        intro k hkn hk
        exact hlt ⟨k, hkn, hk⟩
  rcases h with ⟨n, hn⟩
  exact aux n hn

/-- All `r`-tuples of elements of a list `F`. -/
def allTuples {α : Type} : (r : Nat) → List α → List (Fin r → α)
  | 0, _ => [fun i => Fin.elim0 i]
  | r + 1, F =>
    F.flatMap (fun a =>
      (allTuples r F).map (fun t (i : Fin (r + 1)) =>
        if h : i.val = 0 then a else t ⟨i.val - 1, by omega⟩))

theorem mem_allTuples {α : Type} (r : Nat) (F : List α) (x : Fin r → α) :
    x ∈ allTuples r F ↔ ∀ i : Fin r, x i ∈ F := by
  induction r with
  | zero =>
    simp only [allTuples, List.mem_singleton]
    constructor
    · intro _ i; exact Fin.elim0 i
    · intro _; funext i; exact Fin.elim0 i
  | succ r ih =>
    simp only [allTuples, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨a, haF, t, ht, rfl⟩ i
      by_cases h0 : i.val = 0
      · simp [h0, haF]
      · simp [h0]
        exact (ih t).mp ht ⟨i.val - 1, by omega⟩
    · intro hx
      let a := x ⟨0, Nat.zero_lt_succ r⟩
      let t : Fin r → α := fun j => x ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
      refine ⟨a, hx ⟨0, Nat.zero_lt_succ r⟩, t,
        (ih t).mpr (fun j => hx ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩), ?_⟩
      funext i
      by_cases h0 : i.val = 0
      · simp only [h0, dite_true, a]
        congr 1; exact Fin.ext h0.symm
      · simp only [h0, dite_false, t]
        congr 1; apply Fin.ext; dsimp; omega

/-- All lists `u` of the same length as `ks` with `u[i] < ks[i]` coordinatewise. -/
def boundedLists : List Nat → List (List Nat)
  | [] => [[]]
  | k :: ks => (List.range k).flatMap (fun a => (boundedLists ks).map (fun rest => a :: rest))

theorem mem_boundedLists (ks u : List Nat) :
    u ∈ boundedLists ks ↔
      u.length = ks.length ∧ ∀ (i : Nat), i < ks.length → u.getD i 0 < ks.getD i 0 := by
  induction ks generalizing u with
  | nil =>
    simp only [boundedLists, List.mem_singleton, List.length_nil]
    constructor
    · rintro rfl; exact ⟨rfl, fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
    · rintro ⟨hlen, _⟩; exact List.eq_nil_of_length_eq_zero hlen
  | cons k ks ih =>
    simp only [boundedLists, List.mem_flatMap, List.mem_range, List.mem_map, List.length_cons]
    constructor
    · rintro ⟨a, hak, rest, hrest, rfl⟩
      rcases (ih rest).mp hrest with ⟨hlen, hcoord⟩
      refine ⟨by simp [hlen], ?_⟩
      intro i hi
      cases i with
      | zero => simpa using hak
      | succ j =>
        simpa using hcoord j (Nat.lt_of_succ_lt_succ hi)
    · rintro ⟨hlen, hcoord⟩
      cases u with
      | nil => simp at hlen
      | cons a rest =>
        simp only [List.length_cons] at hlen
        have ha : a < k := by simpa using hcoord 0 (Nat.zero_lt_succ ks.length)
        have hrest : rest ∈ boundedLists ks := by
          apply (ih rest).mpr
          refine ⟨by omega, fun j hj => ?_⟩
          simpa using hcoord (j + 1) (Nat.succ_lt_succ hj)
        exact ⟨a, ha, rest, hrest, rfl⟩

/-! ## 2. Explicit Pairing and Encoding of `List Nat` into `Nat` -/

/-- Triangular number `s * (s + 1) / 2`. -/
def tri (s : Nat) : Nat := (s * (s + 1)) / 2

private theorem tri_succ (s : Nat) : tri (s + 1) = tri s + (s + 1) := by
  unfold tri
  have h1 : (s + 1) * (s + 1 + 1) = s * (s + 1) + 2 * (s + 1) := by
    have hmul : (s + 1) * (s + 2) = (s + 1) * s + (s + 1) * 2 := Nat.mul_add (s + 1) s 2
    rw [show s + 1 + 1 = s + 2 from rfl, hmul, Nat.mul_comm (s + 1) s, Nat.mul_comm (s + 1) 2]
  rw [h1]
  omega

/-- Cantor pairing function `Nat × Nat → Nat`. -/
def pair (a b : Nat) : Nat :=
  tri (a + b) + b

private theorem pair_diag_mono {s₁ s₂ : Nat} (h : s₁ < s₂) :
    tri s₁ + s₁ < tri s₂ := by
  have hstep : ∀ d, tri s₁ + s₁ < tri (s₁ + 1 + d) := by
    intro d
    induction d with
    | zero =>
      simp only [Nat.add_zero]
      have := tri_succ s₁
      omega
    | succ d ih =>
      have hrew : s₁ + 1 + (d + 1) = (s₁ + 1 + d) + 1 := by omega
      rw [hrew]
      have := tri_succ (s₁ + 1 + d)
      omega
  have hd : s₂ = s₁ + 1 + (s₂ - s₁ - 1) := by omega
  rw [hd]
  exact hstep (s₂ - s₁ - 1)

theorem pair_inj {a₁ b₁ a₂ b₂ : Nat} (h : pair a₁ b₁ = pair a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  unfold pair at h
  by_cases hlt : a₁ + b₁ < a₂ + b₂
  · have hm := pair_diag_mono hlt
    omega
  · by_cases hgt : a₂ + b₂ < a₁ + b₁
    · have hm := pair_diag_mono hgt
      omega
    · have heq : a₁ + b₁ = a₂ + b₂ := by omega
      rw [heq] at h
      have hb : b₁ = b₂ := by omega
      exact ⟨by omega, hb⟩

theorem pair_ge_left (a b : Nat) : a ≤ pair a b := by
  unfold pair
  have h1 : ∀ s, s ≤ tri s := by
    intro s
    induction s with
    | zero => unfold tri; omega
    | succ s ih =>
      have := tri_succ s
      omega
  have := h1 (a + b)
  omega

/-- Injective encoding of `List Nat` into `Nat`. -/
def encodeList : List Nat → Nat
  | [] => 0
  | x :: xs => pair x (encodeList xs) + 1

theorem encodeList_inj {l₁ l₂ : List Nat} (h : encodeList l₁ = encodeList l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons y ys => simp [encodeList] at h
  | cons x xs ih =>
    cases l₂ with
    | nil => simp [encodeList] at h
    | cons y ys =>
      simp only [encodeList] at h
      have hp : pair x (encodeList xs) = pair y (encodeList ys) := by omega
      rcases pair_inj hp with ⟨hxy, hxs⟩
      rw [hxy, ih hxs]

noncomputable def decodeList (n : Nat) : List Nat :=
  open Classical in
  if h : ∃ l : List Nat, encodeList l = n then Classical.choose h else []

theorem decodeList_encodeList (l : List Nat) : decodeList (encodeList l) = l := by
  classical
  unfold decodeList
  have h : ∃ l' : List Nat, encodeList l' = encodeList l := ⟨l, rfl⟩
  simp only [h, dite_true]
  exact encodeList_inj (Classical.choose_spec h)

/-! ## 3. Topological Spaces, Product Topology, and Lindelof Property -/

structure TopSpace (X : Type) where
  IsOpen : Set X → Prop
  isOpen_univ : IsOpen Set.univ
  isOpen_inter : ∀ {U V}, IsOpen U → IsOpen V → IsOpen (Set.inter U V)
  isOpen_sUnion : ∀ {F : Set (Set X)}, (∀ U, F U → IsOpen U) → IsOpen (Set.sUnion F)

theorem TopSpace.isOpen_empty {X : Type} (T : TopSpace X) : T.IsOpen Set.empty := by
  have h : Set.empty = Set.sUnion (fun (_ : Set X) => False) :=
    set_ext (fun _ => ⟨False.elim, fun ⟨_, hf, _⟩ => hf⟩)
  rw [h]
  exact T.isOpen_sUnion (fun _ hf => False.elim hf)

theorem TopSpace.isOpen_union {X : Type} (T : TopSpace X) {U V : Set X}
    (hU : T.IsOpen U) (hV : T.IsOpen V) : T.IsOpen (Set.union U V) := by
  have h : Set.union U V = Set.sUnion (fun W => W = U ∨ W = V) := by
    apply set_ext; intro x; constructor
    · intro hx; cases hx with
      | inl hxU => exact ⟨U, Or.inl rfl, hxU⟩
      | inr hxV => exact ⟨V, Or.inr rfl, hxV⟩
    · rintro ⟨W, hW | hW, hxW⟩
      · exact Or.inl (hW ▸ hxW)
      · exact Or.inr (hW ▸ hxW)
  rw [h]
  apply T.isOpen_sUnion
  rintro W (rfl | rfl)
  · exact hU
  · exact hV

theorem TopSpace.isOpen_listUnion {X : Type} (T : TopSpace X) {L : List (Set X)}
    (hL : ∀ U, U ∈ L → T.IsOpen U) : T.IsOpen (listUnion L) := by
  induction L with
  | nil =>
    have h : listUnion ([] : List (Set X)) = Set.empty :=
      set_ext (fun _ => ⟨(fun h => by rcases h with ⟨_, hm, _⟩; cases hm), False.elim⟩)
    rw [h]; exact T.isOpen_empty
  | cons A As ih =>
    have h : listUnion (A :: As) = Set.union A (listUnion As) := by
      apply set_ext; intro x; constructor
      · rintro ⟨U, hm, hxU⟩
        cases hm with
        | head => exact Or.inl hxU
        | tail _ hm' => exact Or.inr ⟨U, hm', hxU⟩
      · intro hx; cases hx with
        | inl hxA => exact ⟨A, List.Mem.head _, hxA⟩
        | inr hAs => rcases hAs with ⟨U, hm', hxU⟩; exact ⟨U, List.Mem.tail _ hm', hxU⟩
    rw [h]
    exact T.isOpen_union (hL A (List.Mem.head _)) (ih (fun U hm => hL U (List.Mem.tail _ hm)))

theorem TopSpace.isOpen_listInter {X : Type} (T : TopSpace X) {L : List (Set X)}
    (hL : ∀ U, U ∈ L → T.IsOpen U) : T.IsOpen (listInter L) := by
  induction L with
  | nil =>
    have h : listInter ([] : List (Set X)) = Set.univ :=
      set_ext (fun _ => ⟨fun _ => trivial, fun _ _ hm => by cases hm⟩)
    rw [h]; exact T.isOpen_univ
  | cons A As ih =>
    have h : listInter (A :: As) = Set.inter A (listInter As) := by
      apply set_ext; intro x; constructor
      · intro hx
        exact ⟨hx A (List.Mem.head _), fun U hm => hx U (List.Mem.tail _ hm)⟩
      · rintro ⟨hxA, hxAs⟩ U hm
        cases hm with
        | head => exact hxA
        | tail _ hm' => exact hxAs U hm'
    rw [h]
    exact T.isOpen_inter (hL A (List.Mem.head _)) (ih (fun U hm => hL U (List.Mem.tail _ hm)))

/-- Product topology on `Fin r → X`. -/
def prodTopSpace {X : Type} (T : TopSpace X) (r : Nat) : TopSpace (Fin r → X) where
  IsOpen W := ∀ x, W x →
    ∃ U : Fin r → Set X, (∀ i, T.IsOpen (U i)) ∧ (∀ i, U i (x i)) ∧
      ∀ y, (∀ i, U i (y i)) → W y
  isOpen_univ := fun _ _ =>
    ⟨fun _ => Set.univ, fun _ => T.isOpen_univ, fun _ => trivial, fun _ _ => trivial⟩
  isOpen_inter := fun hW₁ hW₂ x ⟨hx₁, hx₂⟩ => by
    rcases hW₁ x hx₁ with ⟨U₁, hU₁o, hU₁x, hU₁s⟩
    rcases hW₂ x hx₂ with ⟨U₂, hU₂o, hU₂x, hU₂s⟩
    refine ⟨fun i => Set.inter (U₁ i) (U₂ i), fun i => T.isOpen_inter (hU₁o i) (hU₂o i),
      fun i => ⟨hU₁x i, hU₂x i⟩,
      fun y hy => ⟨hU₁s y (fun i => (hy i).1), hU₂s y (fun i => (hy i).2)⟩⟩
  isOpen_sUnion := fun hF x ⟨W, hWF, hxW⟩ => by
    rcases hF W hWF x hxW with ⟨U, hUo, hUx, hUs⟩
    exact ⟨U, hUo, hUx, fun y hy => ⟨W, hWF, hUs y hy⟩⟩

/-- The diagonal power `U^r ⊆ X^r`. -/
def diagPow {X : Type} (r : Nat) (U : Set X) : Set (Fin r → X) :=
  fun x => ∀ i : Fin r, U (x i)

theorem isOpen_diagPow {X : Type} (T : TopSpace X) (r : Nat) {U : Set X} (hU : T.IsOpen U) :
    (prodTopSpace T r).IsOpen (diagPow r U) :=
  fun _ hx => ⟨fun _ => U, fun _ => hU, hx, fun _ hy => hy⟩

/-- An unrestricted open cover (may contain `Set.univ`). -/
def IsRawOpenCover {X : Type} (T : TopSpace X) (C : Set (Set X)) : Prop :=
  (∀ U, C U → T.IsOpen U) ∧ ∀ x, ∃ U, C U ∧ U x

/-- A topological space is Lindelof if every nonempty open cover has a countable subcover. -/
def IsLindelof {X : Type} (T : TopSpace X) : Prop :=
  ∀ C : Set (Set X), IsRawOpenCover T C → (∃ U, C U) →
    ∃ e : Nat → Set X, (∀ n, C (e n)) ∧ ∀ x, ∃ n, e n x

/-- Second-countability (countable basis), satisfied by every subspace of R. -/
def IsSecondCountable {X : Type} (T : TopSpace X) : Prop :=
  ∃ B : Nat → Set X, (∀ n, T.IsOpen (B n)) ∧
    ∀ U, T.IsOpen U → ∀ x, U x → ∃ n, B n x ∧ Set.subset (B n) U

theorem secondCountable_pow {X : Type} (T : TopSpace X) (hSC : IsSecondCountable T) (r : Nat) :
    IsSecondCountable (prodTopSpace T r) := by
  rcases hSC with ⟨B, hBo, hBbase⟩
  let boxOf (l : List Nat) : Set (Fin r → X) :=
    fun x => ∀ i : Fin r, match l[i.val]? with
      | some k => B k (x i)
      | none => True
  refine ⟨fun n => boxOf (decodeList n), ?_, ?_⟩
  · intro n x hx
    refine ⟨fun i => match (decodeList n)[i.val]? with | some k => B k | none => Set.univ,
      ?_, ?_, ?_⟩
    · intro i; dsimp only; cases h : (decodeList n)[i.val]? with
      | none => exact T.isOpen_univ
      | some k => exact hBo k
    · intro i; have hxi := hx i; cases h : (decodeList n)[i.val]? with
      | none => exact trivial
      | some k => rw [h] at hxi; exact hxi
    · intro y hy i; have hyi := hy i; cases h : (decodeList n)[i.val]? with
      | none => exact trivial
      | some k => dsimp only at hyi; rw [h] at hyi; exact hyi
  · intro W hW x hxW
    rcases hW x hxW with ⟨U, hUo, hUx, hUs⟩
    have hch : ∀ i : Fin r, ∃ k, B k (x i) ∧ Set.subset (B k) (U i) :=
      fun i => hBbase (U i) (hUo i) (x i) (hUx i)
    let ks : Fin r → Nat := fun i => Classical.choose (hch i)
    have hks : ∀ i : Fin r, B (ks i) (x i) ∧ Set.subset (B (ks i)) (U i) :=
      fun i => Classical.choose_spec (hch i)
    let l : List Nat := List.ofFn ks
    refine ⟨encodeList l, ?_, ?_⟩
    · dsimp only
      rw [decodeList_encodeList]
      intro i
      have hget : l[i.val]? = some (ks i) := by simp [l]
      rw [hget]
      exact (hks i).1
    · intro y hy
      rw [decodeList_encodeList] at hy
      apply hUs y
      intro i
      have hget : l[i.val]? = some (ks i) := by simp [l]
      have hyi := hy i
      rw [hget] at hyi
      exact (hks i).2 (y i) hyi

theorem secondCountable_lindelof {X : Type} (T : TopSpace X) (hSC : IsSecondCountable T) :
    IsLindelof T := by
  classical
  rcases hSC with ⟨B, _, hBbase⟩
  intro C ⟨hCo, hCcov⟩ ⟨U0, hU0⟩
  let pick (n : Nat) : Set X :=
    if h : ∃ U, C U ∧ Set.subset (B n) U then Classical.choose h else U0
  refine ⟨pick, ?_, ?_⟩
  · intro n
    dsimp only [pick]
    split
    · rename_i hex
      exact (Classical.choose_spec hex).1
    · exact hU0
  · intro x
    rcases hCcov x with ⟨U, hUC, hxU⟩
    rcases hBbase U (hCo U hUC) x hxU with ⟨n, hxBn, hBnU⟩
    refine ⟨n, ?_⟩
    dsimp only [pick]
    have hex : ∃ V, C V ∧ Set.subset (B n) V := ⟨U, hUC, hBnU⟩
    simp only [hex, dite_true]
    exact (Classical.choose_spec hex).2 x hxBn

theorem secondCountable_pow_lindelof {X : Type} (T : TopSpace X) (hSC : IsSecondCountable T)
    (r : Nat) : IsLindelof (prodTopSpace T r) :=
  secondCountable_lindelof (prodTopSpace T r) (secondCountable_pow T hSC r)

/-! ## 4. Cover Families, Selection Principles, and Games -/

/-- A nontrivial open cover of `X`: open sets covering `X`, not containing `X` itself. -/
def IsOpenCover {X : Type} (T : TopSpace X) (C : Set (Set X)) : Prop :=
  (∀ U, C U → T.IsOpen U) ∧ (∀ x, ∃ U, C U ∧ U x) ∧ ¬ C Set.univ

/-- An open `n`-cover of `X` (`O_n`): nontrivial open cover where every `n`-tuple is in some member. -/
def IsNCover {X : Type} (T : TopSpace X) (n : Nat) (C : Set (Set X)) : Prop :=
  IsOpenCover T C ∧ ∀ f : Fin n → X, ∃ U, C U ∧ ∀ i, U (f i)

/-- An open `omega`-cover of `X` (`Omega`): nontrivial open cover that is an `n`-cover for every `n`. -/
def IsOmegaCover {X : Type} (T : TopSpace X) (C : Set (Set X)) : Prop :=
  IsOpenCover T C ∧ ∀ (n : Nat) (f : Fin n → X), ∃ U, C U ∧ ∀ i, U (f i)

/-- An `omega`-groupable open `omega`-cover (`Omega^gp`, Kocinac-Scheepers `coc7`):
    an `omega`-cover partitionable into pairwise disjoint finite sets `G_j` such that
    every finite tuple lies in some member of `G_j` for all but finitely many `j`. -/
def IsOmegaGpCover {X : Type} (T : TopSpace X) (C : Set (Set X)) : Prop :=
  IsOmegaCover T C ∧
    ∃ G : Nat → List (Set X),
      (∀ j U, U ∈ G j → C U) ∧
      (∀ U, C U → ∃ j, U ∈ G j) ∧
      (∀ j₁ j₂ U, U ∈ G j₁ → U ∈ G j₂ → j₁ = j₂) ∧
      (∀ (n : Nat) (f : Fin n → X), ∃ J, ∀ j ≥ J, ∃ U, U ∈ G j ∧ ∀ i, U (f i))

theorem omegaCover_is_nCover {X : Type} {T : TopSpace X} {C : Set (Set X)}
    (h : IsOmegaCover T C) (n : Nat) : IsNCover T n C :=
  ⟨h.1, h.2 n⟩

/-- The selection principle `S_fin(U_fam, V_fam)`. -/
def S_fin {X : Type} (U_fam V_fam : Set (Set (Set X))) : Prop :=
  ∀ seq : Nat → Set (Set X), (∀ n, U_fam (seq n)) →
    ∃ F : Nat → List (Set X), (∀ n U, U ∈ F n → seq n U) ∧ V_fam (fun U => ∃ n, U ∈ F n)

/-- Menger property on a topological space `T` (for all unrestricted open covers). -/
def IsMenger {Y : Type} (T : TopSpace Y) : Prop :=
  ∀ seq : Nat → Set (Set Y), (∀ n, IsRawOpenCover T (seq n)) →
    ∃ F : Nat → List (Set Y), (∀ n U, U ∈ F n → seq n U) ∧ ∀ y, ∃ n, listUnion (F n) y

/-- Hurewicz property on a topological space `T` (for all unrestricted open covers). -/
def IsHurewicz {Y : Type} (T : TopSpace Y) : Prop :=
  ∀ seq : Nat → Set (Set Y), (∀ n, IsRawOpenCover T (seq n)) →
    ∃ F : Nat → List (Set Y), (∀ n U, U ∈ F n → seq n U) ∧
      ∀ y, ∃ N, ∀ n ≥ N, listUnion (F n) y

theorem hurewicz_implies_menger {Y : Type} {T : TopSpace Y} (hH : IsHurewicz T) :
    IsMenger T := by
  intro seq hseq
  rcases hH seq hseq with ⟨F, hFsub, hFcov⟩
  refine ⟨F, hFsub, fun y => ?_⟩
  rcases hFcov y with ⟨N, hN⟩
  exact ⟨N, hN N (Nat.le_refl N)⟩

/-- Legal partial history `h` of TWO's moves against strategy `σ`. -/
def IsLegalPrefix {X : Type} (σ : List (List (Set X)) → Set (Set X))
    (h : List (List (Set X))) : Prop :=
  ∀ (k : Nat) (hk : k < h.length), ∀ U, U ∈ h[k] → σ (h.take k) U

/-- A legal strategy for ONE in `G_fin({F_n}, V)`: outputs a cover in `F h.length`
    on every legal partial history `h`. -/
def IsLegalOneStrategy {X : Type} (F_seq : Nat → Set (Set (Set X)))
    (σ : List (List (Set X)) → Set (Set X)) : Prop :=
  ∀ h : List (List (Set X)), IsLegalPrefix σ h → F_seq h.length (σ h)

/-- Prefix `[play 0, play 1, ..., play (n-1)]` of a play of TWO. -/
def playPrefix {X : Type} (play : Nat → List (Set X)) (n : Nat) : List (List (Set X)) :=
  (List.range n).map play

theorem playPrefix_length {X : Type} (play : Nat → List (Set X)) (n : Nat) :
    (playPrefix play n).length = n := by
  simp [playPrefix]

/-- A legal infinite play of TWO against ONE's strategy `σ`. -/
def IsLegalTwoPlay {X : Type} (σ : List (List (Set X)) → Set (Set X))
    (play : Nat → List (Set X)) : Prop :=
  ∀ n U, U ∈ play n → σ (playPrefix play n) U

/-- ONE has a winning strategy in `G_fin({F_n}, V)`. -/
def OneHasWinningStrategy {X : Type} (F_seq : Nat → Set (Set (Set X)))
    (V_fam : Set (Set (Set X))) : Prop :=
  ∃ σ : List (List (Set X)) → Set (Set X),
    IsLegalOneStrategy F_seq σ ∧
    ∀ play : Nat → List (Set X), IsLegalTwoPlay σ play →
      ¬ V_fam (fun U => ∃ n, U ∈ play n)

/-- ONE has no winning strategy in `G_fin({F_n}, V)`. -/
def OneNoWinningStrategy {X : Type} (F_seq : Nat → Set (Set (Set X)))
    (V_fam : Set (Set (Set X))) : Prop :=
  ¬ OneHasWinningStrategy F_seq V_fam

/-! ## 5. Forward Direction: No Winning Strategy for ONE implies `S_fin(Omega, V)` -/

theorem oneNoWinning_implies_sfin {X : Type} {T : TopSpace X}
    {F_seq : Nat → Set (Set (Set X))} {V_fam : Set (Set (Set X))}
    (hsub : ∀ n C, IsOmegaCover T C → F_seq n C)
    (hno : OneNoWinningStrategy F_seq V_fam) :
    S_fin (IsOmegaCover T) V_fam := by
  classical
  intro seq hseq
  let σ : List (List (Set X)) → Set (Set X) := fun h => seq h.length
  have hleg : IsLegalOneStrategy F_seq σ :=
    fun h _ => hsub h.length (seq h.length) (hseq h.length)
  apply Classical.byContradiction
  intro hfail
  apply hno
  refine ⟨σ, hleg, fun play hplay hwin => ?_⟩
  apply hfail
  refine ⟨play, ?_, hwin⟩
  intro n U hU
  have := hplay n U hU
  simpa [σ, playPrefix_length] using this

/-! ## 6. Power Characterizations of `S_fin(Omega, Omega)` and `S_fin(Omega, Omega^gp)` -/

/-- Helper: given an open cover `W` of `X^r` with no finite subcover, build a nontrivial
    open `omega`-cover `C` of `X` such that every `U ∈ C` has `U^r` covered by a finite
    subcollection of `W`. -/
private theorem omegaCover_from_powCover {X : Type} (T : TopSpace X) (r : Nat)
    (W : Set (Set (Fin r → X))) (hW : IsRawOpenCover (prodTopSpace T r) W)
    (hnoFin : ¬ ∃ L : List (Set (Fin r → X)), (∀ w ∈ L, W w) ∧ ∀ y, listUnion L y) :
    ∃ C : Set (Set X), IsOmegaCover T C ∧
      ∀ U, C U → ∃ L : List (Set (Fin r → X)),
        (∀ w ∈ L, W w) ∧ Set.subset (diagPow r U) (listUnion L) := by
  classical
  have hcov : ∀ x : Fin r → X,
      ∃ w : Set (Fin r → X), W w ∧
        ∃ B : Fin r → Set X, (∀ i, T.IsOpen (B i)) ∧ (∀ i, B i (x i)) ∧
          ∀ y, (∀ i, B i (y i)) → w y := by
    intro x
    rcases hW.2 x with ⟨w, hwW, hxw⟩
    rcases hW.1 w hwW x hxw with ⟨B, hBo, hBx, hBs⟩
    exact ⟨w, hwW, B, hBo, hBx, hBs⟩
  let wOf (x : Fin r → X) : Set (Fin r → X) := Classical.choose (hcov x)
  have hwOf_mem (x : Fin r → X) : W (wOf x) := (Classical.choose_spec (hcov x)).1
  let boxOf (x : Fin r → X) : Fin r → Set X :=
    Classical.choose (Classical.choose_spec (hcov x)).2
  have hboxOf_open (x : Fin r → X) (i : Fin r) : T.IsOpen (boxOf x i) :=
    (Classical.choose_spec (Classical.choose_spec (hcov x)).2).1 i
  have hboxOf_self (x : Fin r → X) (i : Fin r) : boxOf x i (x i) :=
    (Classical.choose_spec (Classical.choose_spec (hcov x)).2).2.1 i
  have hboxOf_sub (x : Fin r → X) (y : Fin r → X) :
      (∀ i, boxOf x i (y i)) → wOf x y :=
    (Classical.choose_spec (Classical.choose_spec (hcov x)).2).2.2 y
  let V (F : List X) (a : X) : Set X :=
    listInter ((allTuples r F).flatMap (fun x =>
      (List.finRange r).map (fun i => if x i = a then boxOf x i else Set.univ)))
  let U (F : List X) : Set X := listUnion (F.map (V F))
  have hV_open (F : List X) (a : X) : T.IsOpen (V F a) := by
    apply T.isOpen_listInter
    intro S hS
    simp only [List.mem_flatMap, List.mem_map] at hS
    rcases hS with ⟨x, _, i, _, rfl⟩
    split
    · exact hboxOf_open x i
    · exact T.isOpen_univ
  have hV_self (F : List X) (a : X) : V F a a := by
    intro S hS
    simp only [List.mem_flatMap, List.mem_map] at hS
    rcases hS with ⟨x, _, i, _, rfl⟩
    split
    · rename_i heq; rw [← heq]; exact hboxOf_self x i
    · trivial
  have hV_sub (F : List X) (x : Fin r → X) (hx : x ∈ allTuples r F) (i : Fin r) (z : X) :
      V F (x i) z → boxOf x i z := by
    intro hz
    have hmem : boxOf x i ∈ (allTuples r F).flatMap (fun x' =>
        (List.finRange r).map (fun i' => if x' i' = x i then boxOf x' i' else Set.univ)) := by
      simp only [List.mem_flatMap, List.mem_map]
      refine ⟨x, hx, i, List.mem_finRange i, ?_⟩
      simp
    exact hz (boxOf x i) hmem
  have hU_open (F : List X) : T.IsOpen (U F) := by
    apply T.isOpen_listUnion
    intro S hS
    simp only [List.mem_map] at hS
    rcases hS with ⟨a, _, rfl⟩
    exact hV_open F a
  have hU_mem (F : List X) {a : X} (ha : a ∈ F) : U F a :=
    ⟨V F a, List.mem_map.mpr ⟨a, ha, rfl⟩, hV_self F a⟩
  have hU_pow (F : List X) :
      Set.subset (diagPow r (U F)) (listUnion ((allTuples r F).map wOf)) := by
    intro y hy
    have hpick : ∀ i : Fin r, ∃ a, a ∈ F ∧ V F a (y i) := by
      intro i
      rcases hy i with ⟨S, hS, hyS⟩
      simp only [List.mem_map] at hS
      rcases hS with ⟨a, haF, rfl⟩
      exact ⟨a, haF, hyS⟩
    let x : Fin r → X := fun i => Classical.choose (hpick i)
    have hxF : ∀ i : Fin r, x i ∈ F := fun i => (Classical.choose_spec (hpick i)).1
    have hxV : ∀ i : Fin r, V F (x i) (y i) := fun i => (Classical.choose_spec (hpick i)).2
    have hxt : x ∈ allTuples r F := (mem_allTuples r F x).mpr hxF
    refine ⟨wOf x, List.mem_map.mpr ⟨x, hxt, rfl⟩, ?_⟩
    apply hboxOf_sub x y
    intro i
    exact hV_sub F x hxt i (y i) (hxV i)
  have hU_ne_univ (F : List X) : U F ≠ Set.univ := by
    intro heq
    apply hnoFin
    refine ⟨(allTuples r F).map wOf, ?_, ?_⟩
    · intro w hw
      simp only [List.mem_map] at hw
      rcases hw with ⟨x, _, rfl⟩
      exact hwOf_mem x
    · intro y
      apply hU_pow F y
      intro i
      rw [heq]; trivial
  refine ⟨fun S => ∃ F : List X, S = U F, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · rintro S ⟨F, rfl⟩; exact hU_open F
  · intro x; exact ⟨U [x], ⟨[x], rfl⟩, hU_mem [x] (List.Mem.head _)⟩
  · rintro ⟨F, hF⟩; exact hU_ne_univ F hF.symm
  · intro n f
    let F : List X := List.ofFn f
    refine ⟨U F, ⟨F, rfl⟩, fun i => hU_mem F ?_⟩
    exact List.mem_ofFn.mpr ⟨i, rfl⟩
  · rintro S ⟨F, rfl⟩
    refine ⟨(allTuples r F).map wOf, ?_, hU_pow F⟩
    intro w hw
    simp only [List.mem_map] at hw
    rcases hw with ⟨x, _, rfl⟩
    exact hwOf_mem x

/-- If `X` satisfies `S_fin(Omega, Omega)`, then every finite power `X^r` is Menger. -/
theorem sfin_omega_implies_pow_menger {X : Type} {T : TopSpace X}
    (hS : S_fin (IsOmegaCover T) (IsOmegaCover T)) (r : Nat) :
    IsMenger (prodTopSpace T r) := by
  classical
  intro seq hseq
  by_cases hfin : ∃ n, ∃ L : List (Set (Fin r → X)),
      (∀ w ∈ L, seq n w) ∧ ∀ y, listUnion L y
  · rcases hfin with ⟨n0, L0, hL0sub, hL0cov⟩
    refine ⟨fun n => if n = n0 then L0 else [], ?_, ?_⟩
    · intro n w hw
      dsimp only at hw
      split at hw
      · rename_i heq; subst heq; exact hL0sub w hw
      · cases hw
    · intro y
      refine ⟨n0, ?_⟩
      simpa using hL0cov y
  · have hnoFin : ∀ n, ¬ ∃ L : List (Set (Fin r → X)),
        (∀ w ∈ L, seq n w) ∧ ∀ y, listUnion L y :=
      fun n h => hfin ⟨n, h⟩
    have hcov : ∀ n, ∃ C : Set (Set X), IsOmegaCover T C ∧
        ∀ U, C U → ∃ L : List (Set (Fin r → X)),
          (∀ w ∈ L, seq n w) ∧ Set.subset (diagPow r U) (listUnion L) :=
      fun n => omegaCover_from_powCover T r (seq n) (hseq n) (hnoFin n)
    let Cseq (n : Nat) : Set (Set X) := Classical.choose (hcov n)
    have hComega (n : Nat) : IsOmegaCover T (Cseq n) := (Classical.choose_spec (hcov n)).1
    have hCfin (n : Nat) (U : Set X) (hU : Cseq n U) :
        ∃ L : List (Set (Fin r → X)),
          (∀ w ∈ L, seq n w) ∧ Set.subset (diagPow r U) (listUnion L) :=
      (Classical.choose_spec (hcov n)).2 U hU
    rcases hS Cseq hComega with ⟨E, hEsub, hEom⟩
    let liftU (n : Nat) (U : Set X) : List (Set (Fin r → X)) :=
      if h : Cseq n U then Classical.choose (hCfin n U h) else []
    let F (n : Nat) : List (Set (Fin r → X)) := (E n).flatMap (liftU n)
    refine ⟨F, ?_, ?_⟩
    · intro n w hw
      simp only [F, List.mem_flatMap] at hw
      rcases hw with ⟨U, hUE, hwU⟩
      have hUC : Cseq n U := hEsub n U hUE
      dsimp only [liftU] at hwU
      simp only [hUC, dite_true] at hwU
      exact (Classical.choose_spec (hCfin n U hUC)).1 w hwU
    · intro y
      rcases hEom.2 r y with ⟨U, ⟨n, hUE⟩, hyU⟩
      have hUC : Cseq n U := hEsub n U hUE
      have hsub := (Classical.choose_spec (hCfin n U hUC)).2 y hyU
      rcases hsub with ⟨w, hwL, hwy⟩
      refine ⟨n, w, ?_, hwy⟩
      simp only [F, List.mem_flatMap]
      refine ⟨U, hUE, ?_⟩
      dsimp only [liftU]
      simp only [hUC, dite_true]
      exact hwL

/-- Common finite refinement of open covers `seq 0, ..., seq k`. -/
private def refineCover {Y : Type} (seq : Nat → Set (Set Y)) (k : Nat) : Set (Set Y) :=
  fun S => ∃ L : List (Set Y), L.length = k + 1 ∧
    (∀ i, i < k + 1 → seq i (L.getD i Set.univ)) ∧ S = listInter L

private theorem refineCover_isRawOpenCover {Y : Type} (T : TopSpace Y)
    (seq : Nat → Set (Set Y)) (hseq : ∀ n, IsRawOpenCover T (seq n)) (k : Nat) :
    IsRawOpenCover T (refineCover seq k) := by
  constructor
  · rintro S ⟨L, hlen, hmem, rfl⟩
    apply T.isOpen_listInter
    intro U hU
    rcases List.getElem_of_mem hU with ⟨i, hi, rfl⟩
    have hi' : i < k + 1 := hlen ▸ hi
    have hget := hmem i hi'
    have heq : L.getD i Set.univ = L[i] := by simp [List.getD, hi]
    rw [heq] at hget
    exact (hseq i).1 L[i] hget
  · intro y
    let pick (i : Nat) : Set Y := Classical.choose ((hseq i).2 y)
    have hpick_mem (i : Nat) : seq i (pick i) := (Classical.choose_spec ((hseq i).2 y)).1
    have hpick_y (i : Nat) : pick i y := (Classical.choose_spec ((hseq i).2 y)).2
    let L : List (Set Y) := (List.range (k + 1)).map pick
    refine ⟨listInter L, ⟨L, by simp [L], ?_, rfl⟩, ?_⟩
    · intro i hi
      have hget : L.getD i Set.univ = pick i := by simp [L, List.getD, hi]
      rw [hget]
      exact hpick_mem i
    · intro U hU
      simp only [L, List.mem_map, List.mem_range] at hU
      rcases hU with ⟨i, _, rfl⟩
      exact hpick_y i

private theorem refineCover_refines {Y : Type} {seq : Nat → Set (Set Y)} {k i : Nat}
    (hik : i ≤ k) {S : Set Y} (hS : refineCover seq k S) :
    ∃ W, seq i W ∧ Set.subset S W := by
  rcases hS with ⟨L, hlen, hmem, rfl⟩
  have hi : i < k + 1 := Nat.lt_succ_of_le hik
  have hiL : i < L.length := hlen ▸ hi
  refine ⟨L.getD i Set.univ, hmem i hi, fun y hy => ?_⟩
  have hget : L.getD i Set.univ = L[i] := by simp [List.getD, hiL]
  rw [hget]
  exact hy L[i] (List.getElem_mem hiL)

/-- If `X` satisfies `S_fin(Omega, Omega^gp)`, then every finite power `X^r` is Hurewicz. -/
theorem sfin_omegaGp_implies_pow_hurewicz {X : Type} {T : TopSpace X}
    (hS : S_fin (IsOmegaCover T) (IsOmegaGpCover T)) (r : Nat) :
    IsHurewicz (prodTopSpace T r) := by
  classical
  intro seq hseq
  let HasFin (n : Nat) : Prop :=
    ∃ L : List (Set (Fin r → X)), (∀ w ∈ L, seq n w) ∧ ∀ y, listUnion L y
  by_cases hinf : ∀ m, ∃ n ≥ m, ¬ HasFin n
  · let nextNoFin (m : Nat) : Nat :=
      Classical.choose (nat_exists_min (fun n => n ≥ m ∧ ¬ HasFin n) (hinf m))
    have hnext_spec (m : Nat) :
        nextNoFin m ≥ m ∧ ¬ HasFin (nextNoFin m) ∧
          ∀ k < nextNoFin m, ¬ (k ≥ m ∧ ¬ HasFin k) := by
      have h := Classical.choose_spec (nat_exists_min (fun n => n ≥ m ∧ ¬ HasFin n) (hinf m))
      exact ⟨h.1.1, h.1.2, h.2⟩
    let d : Nat → Nat := Nat.rec (nextNoFin 0) (fun _ prev => nextNoFin (prev + 1))
    have hd_zero : d 0 = nextNoFin 0 := rfl
    have hd_succ (k : Nat) : d (k + 1) = nextNoFin (d k + 1) := rfl
    have hd_noFin (k : Nat) : ¬ HasFin (d k) := by
      cases k with
      | zero => exact (hnext_spec 0).2.1
      | succ k => exact (hnext_spec (d k + 1)).2.1
    have hd_strict (k : Nat) : d k < d (k + 1) := by
      have := (hnext_spec (d k + 1)).1
      rw [hd_succ]
      omega
    have hd_ge (k : Nat) : k ≤ d k := by
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have := hd_strict k
        omega
    have hd_mono : ∀ {a b}, a ≤ b → d a ≤ d b := by
      intro a b hab
      induction b with
      | zero =>
        have ha : a = 0 := by omega
        subst ha
        exact Nat.le_refl _
      | succ b ih =>
        cases Nat.lt_or_eq_of_le hab with
        | inl hlt => exact Nat.le_trans (ih (Nat.le_of_lt_succ hlt)) (Nat.le_of_lt (hd_strict b))
        | inr heq => subst heq; exact Nat.le_refl _
    have hd_covers_all : ∀ n, ¬ HasFin n → ∃ k, d k = n := by
      intro n hn
      rcases nat_exists_min (fun k => n ≤ d k) ⟨n, hd_ge n⟩ with ⟨k, hnk, hmin⟩
      refine ⟨k, ?_⟩
      cases k with
      | zero =>
        apply Classical.byContradiction
        intro hne
        have hlt : n < nextNoFin 0 := by rw [hd_zero] at hnk hne; omega
        exact (hnext_spec 0).2.2 n hlt ⟨Nat.zero_le n, hn⟩
      | succ k' =>
        have hprev : d k' < n := by
          have := hmin k' (Nat.lt_succ_self k')
          omega
        apply Classical.byContradiction
        intro hne
        have hlt : n < nextNoFin (d k' + 1) := by rw [hd_succ] at hnk hne; omega
        exact (hnext_spec (d k' + 1)).2.2 n hlt ⟨by omega, hn⟩
    let rseq (k : Nat) : Set (Set (Fin r → X)) := refineCover (fun i => seq (d i)) k
    have hrseq_open (k : Nat) : IsRawOpenCover (prodTopSpace T r) (rseq k) :=
      refineCover_isRawOpenCover (prodTopSpace T r) (fun i => seq (d i)) (fun i => hseq (d i)) k
    have hrseq_noFin (k : Nat) :
        ¬ ∃ L : List (Set (Fin r → X)), (∀ w ∈ L, rseq k w) ∧ ∀ y, listUnion L y := by
      rintro ⟨L, hLsub, hLcov⟩
      apply hd_noFin k
      let liftW (w : Set (Fin r → X)) : Set (Fin r → X) :=
        if h : rseq k w then Classical.choose (refineCover_refines (Nat.le_refl k) h) else w
      refine ⟨L.map liftW, ?_, ?_⟩
      · intro w hw
        simp only [List.mem_map] at hw
        rcases hw with ⟨S, hSL, rfl⟩
        have hSr := hLsub S hSL
        dsimp only [liftW]
        simp only [hSr, dite_true]
        exact (Classical.choose_spec (refineCover_refines (Nat.le_refl k) hSr)).1
      · intro y
        rcases hLcov y with ⟨S, hSL, hyS⟩
        have hSr := hLsub S hSL
        refine ⟨liftW S, List.mem_map.mpr ⟨S, hSL, rfl⟩, ?_⟩
        dsimp only [liftW]
        simp only [hSr, dite_true]
        exact (Classical.choose_spec (refineCover_refines (Nat.le_refl k) hSr)).2 y hyS
    have hcov (k : Nat) := omegaCover_from_powCover T r (rseq k) (hrseq_open k) (hrseq_noFin k)
    let Cseq (k : Nat) : Set (Set X) := Classical.choose (hcov k)
    have hComega (k : Nat) : IsOmegaCover T (Cseq k) := (Classical.choose_spec (hcov k)).1
    have hCfin (k : Nat) (U : Set X) (hU : Cseq k U) :
        ∃ L : List (Set (Fin r → X)),
          (∀ w ∈ L, rseq k w) ∧ Set.subset (diagPow r U) (listUnion L) :=
      (Classical.choose_spec (hcov k)).2 U hU
    rcases hS Cseq hComega with ⟨E, hEsub, _, G, hGsub, _, hGdisj, hGgp⟩
    have hG_avoid (i : Nat) : ∃ J, ∀ j ≥ J, ∀ k < i, ∀ U, U ∈ G j → ¬ U ∈ E k := by
      let prev : List (Set X) := (List.range i).flatMap E
      let idxOf (U : Set X) : Nat :=
        if h : ∃ j, U ∈ G j then Classical.choose h else 0
      refine ⟨natMaxList (prev.map idxOf) + 1, ?_⟩
      intro j hj k hki U hUG hUE
      have hUprev : U ∈ prev := by
        simp only [prev, List.mem_flatMap, List.mem_range]
        exact ⟨k, hki, hUE⟩
      have hex : ∃ j', U ∈ G j' := ⟨j, hUG⟩
      have hj_eq : j = idxOf U := by
        dsimp only [idxOf]
        simp only [hex, dite_true]
        exact hGdisj j (Classical.choose hex) U hUG (Classical.choose_spec hex)
      have hle : idxOf U ≤ natMaxList (prev.map idxOf) :=
        le_natMaxList (List.mem_map.mpr ⟨U, hUprev, rfl⟩)
      omega
    let jSeq : Nat → Nat :=
      Nat.rec (Classical.choose (hG_avoid 0))
        (fun i prev => max (prev + 1) (Classical.choose (hG_avoid (i + 1))))
    have hj_strict (i : Nat) : jSeq i < jSeq (i + 1) := by
      show jSeq i < max (jSeq i + 1) (Classical.choose (hG_avoid (i + 1)))
      have := Nat.le_max_left (jSeq i + 1) (Classical.choose (hG_avoid (i + 1)))
      omega
    have hj_ge_i (i : Nat) : i ≤ jSeq i := by
      induction i with
      | zero => exact Nat.zero_le _
      | succ i ih =>
        have := hj_strict i
        omega
    have hj_avoid (i : Nat) : ∀ k < i, ∀ U, U ∈ G (jSeq i) → ¬ U ∈ E k := by
      cases i with
      | zero => intro k hk; exact False.elim (Nat.not_lt_zero k hk)
      | succ i =>
        have hge : jSeq (i + 1) ≥ Classical.choose (hG_avoid (i + 1)) :=
          Nat.le_max_right _ _
        exact Classical.choose_spec (hG_avoid (i + 1)) (jSeq (i + 1)) hge
    have hlift (i : Nat) (U : Set X) (hUG : U ∈ G (jSeq i)) :
        ∃ L : List (Set (Fin r → X)),
          (∀ w ∈ L, seq (d i) w) ∧ Set.subset (diagPow r U) (listUnion L) := by
      rcases hGsub (jSeq i) U hUG with ⟨k, hUE⟩
      have hik : i ≤ k := by
        apply Classical.byContradiction
        intro hlt
        exact hj_avoid i k (by omega) U hUG hUE
      have hUC : Cseq k U := hEsub k U hUE
      rcases hCfin k U hUC with ⟨L0, hL0r, hL0cov⟩
      let liftW (w : Set (Fin r → X)) : Set (Fin r → X) :=
        if h : rseq k w then Classical.choose (refineCover_refines hik h) else w
      refine ⟨L0.map liftW, ?_, ?_⟩
      · intro w hw
        simp only [List.mem_map] at hw
        rcases hw with ⟨S, hSL, rfl⟩
        have hSr := hL0r S hSL
        dsimp only [liftW]
        simp only [hSr, dite_true]
        exact (Classical.choose_spec (refineCover_refines hik hSr)).1
      · intro y hy
        rcases hL0cov y hy with ⟨S, hSL, hyS⟩
        have hSr := hL0r S hSL
        refine ⟨liftW S, List.mem_map.mpr ⟨S, hSL, rfl⟩, ?_⟩
        dsimp only [liftW]
        simp only [hSr, dite_true]
        exact (Classical.choose_spec (refineCover_refines hik hSr)).2 y hyS
    let F_noFin (i : Nat) : List (Set (Fin r → X)) :=
      (G (jSeq i)).flatMap (fun U =>
        if h : U ∈ G (jSeq i) then Classical.choose (hlift i U h) else [])
    let F (n : Nat) : List (Set (Fin r → X)) :=
      if h : HasFin n then Classical.choose h
      else F_noFin (Classical.choose (hd_covers_all n h))
    refine ⟨F, ?_, ?_⟩
    · intro n w hw
      dsimp only [F] at hw
      split at hw
      · rename_i hfin
        exact (Classical.choose_spec hfin).1 w hw
      · rename_i hnf
        let i := Classical.choose (hd_covers_all n hnf)
        have hdi : d i = n := Classical.choose_spec (hd_covers_all n hnf)
        simp only [F_noFin, List.mem_flatMap] at hw
        rcases hw with ⟨U, hUG, hwU⟩
        simp only [hUG, dite_true] at hwU
        have := (Classical.choose_spec (hlift i U hUG)).1 w hwU
        simpa [hdi] using this
    · intro y
      rcases hGgp r y with ⟨J, hJ⟩
      refine ⟨d J, ?_⟩
      intro n hn
      dsimp only [F]
      split
      · rename_i hfin
        exact (Classical.choose_spec hfin).2 y
      · rename_i hnf
        let i := Classical.choose (hd_covers_all n hnf)
        have hdi : d i = n := Classical.choose_spec (hd_covers_all n hnf)
        have hJi : J ≤ i := by
          apply Classical.byContradiction
          intro hlt
          have h1 : d i < d J := by
            have hle : i + 1 ≤ J := by omega
            have h2 := hd_mono hle
            have h3 := hd_strict i
            omega
          omega
        have hJji : J ≤ jSeq i := Nat.le_trans hJi (hj_ge_i i)
        rcases hJ (jSeq i) hJji with ⟨U, hUG, hyU⟩
        have hsub := (Classical.choose_spec (hlift i U hUG)).2 y hyU
        rcases hsub with ⟨w, hwL, hwy⟩
        refine ⟨w, ?_, hwy⟩
        simp only [F_noFin, List.mem_flatMap]
        refine ⟨U, hUG, ?_⟩
        split
        · exact hwL
        · rename_i hnot; exact False.elim (hnot hUG)
  · have hfin_from : ∃ M, ∀ n ≥ M, HasFin n := by
      apply Classical.byContradiction
      intro hno
      apply hinf
      intro m
      apply Classical.byContradiction
      intro hno2
      apply hno
      refine ⟨m, fun n hnm => ?_⟩
      apply Classical.byContradiction
      intro hnf
      exact hno2 ⟨n, hnm, hnf⟩
    rcases hfin_from with ⟨M, hM⟩
    let F (n : Nat) : List (Set (Fin r → X)) :=
      if h : HasFin n then Classical.choose h else []
    refine ⟨F, ?_, ?_⟩
    · intro n w hw
      dsimp only [F] at hw
      split at hw
      · rename_i hfin; exact (Classical.choose_spec hfin).1 w hw
      · cases hw
    · intro y
      refine ⟨M, fun n hn => ?_⟩
      dsimp only [F]
      split
      · rename_i hfin; exact (Classical.choose_spec hfin).2 y
      · rename_i hnf; exact False.elim (hnf (hM n hn))

/-! ## 7. Countable `omega`-Covers of All-Powers-Hurewicz Spaces Are in `Omega^gp` -/

/-- Every `omega`-cover is infinite: no finite list of members can exhaust it. -/
private theorem omegaCover_infinite {X : Type} {T : TopSpace X} {C : Set (Set X)}
    (hC : IsOmegaCover T C) (L : List (Set X)) (hL : ∀ U ∈ L, C U) :
    ∃ U, C U ∧ ¬ U ∈ L := by
  classical
  have hnotUniv : ∀ U ∈ L, ∃ y : X, ¬ U y := by
    intro U hUL
    apply Classical.byContradiction
    intro hall
    have heq : U = Set.univ := set_ext (fun x => ⟨fun _ => trivial, fun _ => by
      apply Classical.byContradiction; intro hnx; exact hall ⟨x, hnx⟩⟩)
    exact hC.1.2.2 (heq ▸ hL U hUL)
  let f : Fin L.length → X := fun i =>
    Classical.choose (hnotUniv L[i] (List.getElem_mem i.isLt))
  have hf : ∀ i : Fin L.length, ¬ L[i] (f i) := fun i =>
    Classical.choose_spec (hnotUniv L[i] (List.getElem_mem i.isLt))
  rcases hC.2 L.length f with ⟨U, hUC, hfU⟩
  refine ⟨U, hUC, fun hUL => ?_⟩
  rcases List.getElem_of_mem hUL with ⟨i, hi, heq⟩
  have h1 : ¬ L[i] (f ⟨i, hi⟩) := hf ⟨i, hi⟩
  have h2 := hfU ⟨i, hi⟩
  rw [heq] at h1
  exact h1 h2

/-- Helper structure for deduplicating a countable enumeration of an `omega`-cover. -/
private structure InjPrefix {X : Type} (C : Set (Set X)) (n : Nat) where
  elems : List (Set X)
  len : elems.length = n
  mem : ∀ U ∈ elems, C U
  nodup : ∀ (i j : Nat) (hi : i < elems.length) (hj : j < elems.length), elems[i] = elems[j] → i = j

private noncomputable def buildInjPrefix {X : Type} {T : TopSpace X} {C : Set (Set X)}
    (hC : IsOmegaCover T C) (e : Nat → Set X) (he_mem : ∀ n, C (e n))
    (he_surj : ∀ U, C U → ∃ n, e n = U) : (n : Nat) → InjPrefix C n
  | 0 => ⟨[], rfl, (fun _ h => by cases h), fun _ _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
  | n + 1 =>
    let prev := buildInjPrefix hC e he_mem he_surj n
    have hnext : ∃ m, ¬ e m ∈ prev.elems := by
      rcases omegaCover_infinite hC prev.elems prev.mem with ⟨U, hUC, hUnL⟩
      rcases he_surj U hUC with ⟨m, rfl⟩
      exact ⟨m, hUnL⟩
    let hmin := nat_exists_min (fun m => ¬ e m ∈ prev.elems) hnext
    let m := Classical.choose hmin
    have hm : ¬ e m ∈ prev.elems := (Classical.choose_spec hmin).1
    ⟨prev.elems ++ [e m], by simp [prev.len],
      by
        intro U hU
        simp only [List.mem_append, List.mem_singleton] at hU
        cases hU with
        | inl h => exact prev.mem U h
        | inr h => rw [h]; exact he_mem m,
      by
        intro i j hi hj heq
        simp only [List.length_append, List.length_singleton] at hi hj
        by_cases hi' : i < prev.elems.length <;> by_cases hj' : j < prev.elems.length
        · rw [List.getElem_append_left hi', List.getElem_append_left hj'] at heq
          exact prev.nodup i j hi' hj' heq
        · have hj_eq : j = prev.elems.length := by omega
          subst hj_eq
          rw [List.getElem_append_left hi', List.getElem_append_right (Nat.le_refl _)] at heq
          simp only [Nat.sub_self, List.getElem_cons_zero] at heq
          exact False.elim (hm (heq ▸ List.getElem_mem hi'))
        · have hi_eq : i = prev.elems.length := by omega
          subst hi_eq
          rw [List.getElem_append_right (Nat.le_refl _), List.getElem_append_left hj'] at heq
          simp only [Nat.sub_self, List.getElem_cons_zero] at heq
          exact False.elim (hm (heq.symm ▸ List.getElem_mem hj'))
        · omega⟩

/-- Any countable `omega`-cover has an injective enumeration `Nat → Set X`. -/
private theorem omegaCover_inj_enum {X : Type} {T : TopSpace X} {C : Set (Set X)}
    (hC : IsOmegaCover T C) (e : Nat → Set X) (he_mem : ∀ n, C (e n))
    (he_surj : ∀ U, C U → ∃ n, e n = U) :
    ∃ e' : Nat → Set X, (∀ n, C (e' n)) ∧ (∀ U, C U → ∃ n, e' n = U) ∧
      (∀ n₁ n₂, e' n₁ = e' n₂ → n₁ = n₂) := by
  classical
  let B (n : Nat) := buildInjPrefix hC e he_mem he_surj n
  have hB_step (n : Nat) :
      ∃ m, (¬ e m ∈ (B n).elems) ∧ (∀ k < m, e k ∈ (B n).elems) ∧
        (B (n + 1)).elems = (B n).elems ++ [e m] := by
    have hnext : ∃ m, ¬ e m ∈ (B n).elems := by
      rcases omegaCover_infinite hC (B n).elems (B n).mem with ⟨U, hUC, hUnL⟩
      rcases he_surj U hUC with ⟨m, rfl⟩
      exact ⟨m, hUnL⟩
    let hmin := nat_exists_min (fun m => ¬ e m ∈ (B n).elems) hnext
    let m := Classical.choose hmin
    have hm := Classical.choose_spec hmin
    refine ⟨m, hm.1, fun k hkm => ?_, rfl⟩
    apply Classical.byContradiction
    intro hnot
    exact hm.2 k hkm hnot
  have hB_prefix : ∀ (n k : Nat) (hk : k < n),
      (B n).elems[k]'(by rw [(B n).len]; exact hk) =
      (B (k + 1)).elems[k]'(by rw [(B (k + 1)).len]; exact Nat.lt_succ_self k) := by
    intro n
    induction n with
    | zero => intro k hk; exact False.elim (Nat.not_lt_zero k hk)
    | succ n ih =>
      intro k hk
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with
      | inl hlt =>
        have hlt' : k < (B n).elems.length := by rw [(B n).len]; exact hlt
        rcases hB_step n with ⟨m, _, _, hstep⟩
        have h1 : (B (n + 1)).elems[k]'(by rw [(B (n + 1)).len]; exact hk) =
            (B n).elems[k]'hlt' := by
          simp only [hstep, List.getElem_append_left hlt']
        rw [h1]
        exact ih k hlt
      | inr heq => subst heq; rfl
  have hB_mono : ∀ a b, a ≤ b → ∀ S, S ∈ (B a).elems → S ∈ (B b).elems := by
    intro a b hab
    induction b with
    | zero =>
      have ha : a = 0 := by omega
      subst ha
      exact fun _ h => h
    | succ b ih =>
      cases Nat.lt_or_eq_of_le hab with
      | inl hlt =>
        intro S hS
        rcases hB_step b with ⟨m, _, _, hstep⟩
        rw [hstep]
        exact List.mem_append_left _ (ih (Nat.le_of_lt_succ hlt) S hS)
      | inr heq => subst heq; exact fun _ h => h
  let e' (k : Nat) : Set X :=
    (B (k + 1)).elems[k]'(by rw [(B (k + 1)).len]; exact Nat.lt_succ_self k)
  refine ⟨e', ?_, ?_, ?_⟩
  · intro k
    exact (B (k + 1)).mem (e' k) (List.getElem_mem _)
  · intro U hUC
    rcases he_surj U hUC with ⟨m, rfl⟩
    have hreach : ∀ m, e m ∈ (B (m + 1)).elems := by
      intro m
      induction m using Nat.strongRecOn with
      | ind m ih =>
        rcases hB_step m with ⟨m', hm'_not, hm'_min, hstep⟩
        rw [hstep]
        by_cases hmem : e m ∈ (B m).elems
        · exact List.mem_append_left _ hmem
        · have hm'_le : m' ≤ m := by
            apply Classical.byContradiction; intro hgt
            exact hmem (hm'_min m (by omega))
          have hm'_eq : m' = m := by
            apply Classical.byContradiction; intro hne
            have hlt : m' < m := by omega
            have hin : e m' ∈ (B (m' + 1)).elems := ih m' hlt
            have hinm : e m' ∈ (B m).elems := hB_mono (m' + 1) m (by omega) (e m') hin
            exact hm'_not hinm
          rw [hm'_eq]
          exact List.mem_append_right _ (List.Mem.head _)
    rcases List.getElem_of_mem (hreach m) with ⟨k, hk, heq⟩
    have hk' : k < m + 1 := by rw [← (B (m + 1)).len]; exact hk
    refine ⟨k, ?_⟩
    dsimp only [e']
    rw [← hB_prefix (m + 1) k hk']
    exact heq
  · intro n₁ n₂ heq
    let N := max n₁ n₂ + 1
    have h1 : n₁ < N := by omega
    have h2 : n₂ < N := by omega
    have h1' : n₁ < (B N).elems.length := by rw [(B N).len]; exact h1
    have h2' : n₂ < (B N).elems.length := by rw [(B N).len]; exact h2
    have heq' : (B N).elems[n₁]'h1' = (B N).elems[n₂]'h2' := by
      rw [hB_prefix N n₁ h1, hB_prefix N n₂ h2]
      exact heq
    exact (B N).nodup n₁ n₂ h1' h2' heq'

/-- Key Lemma: If every finite power `X^r` (`r ≥ 1`) is Hurewicz, then every countable
    `omega`-cover of `X` belongs to `Omega^gp`. -/
theorem countable_omega_is_omegaGp {X : Type} {T : TopSpace X}
    (hH : ∀ r ≥ 1, IsHurewicz (prodTopSpace T r))
    {C : Set (Set X)} (hC : IsOmegaCover T C)
    (hcnt : ∃ e : Nat → Set X, (∀ n, C (e n)) ∧ ∀ U, C U → ∃ n, e n = U) :
    IsOmegaGpCover T C := by
  classical
  rcases hcnt with ⟨e0, he0_mem, he0_surj⟩
  rcases omegaCover_inj_enum hC e0 he0_mem he0_surj with ⟨e, he_mem, he_surj, he_inj⟩
  let blockPow (r k m : Nat) : Set (Fin r → X) :=
    fun x => ∃ n, k ≤ n ∧ n ≤ m ∧ diagPow r (e n) x
  have hblockPow_open (r k m : Nat) : (prodTopSpace T r).IsOpen (blockPow r k m) := by
    have heq : blockPow r k m =
        listUnion (((List.range (m + 1 - k)).map (fun j => diagPow r (e (k + j))))) := by
      apply set_ext; intro x; constructor
      · rintro ⟨n, hkn, hnm, hxn⟩
        refine ⟨diagPow r (e n), ?_, hxn⟩
        simp only [List.mem_map, List.mem_range]
        exact ⟨n - k, by omega, by congr 2; omega⟩
      · rintro ⟨S, hS, hxS⟩
        simp only [List.mem_map, List.mem_range] at hS
        rcases hS with ⟨j, hj, rfl⟩
        exact ⟨k + j, by omega, by omega, hxS⟩
    rw [heq]
    apply (prodTopSpace T r).isOpen_listUnion
    intro S hS
    simp only [List.mem_map] at hS
    rcases hS with ⟨j, _, rfl⟩
    exact isOpen_diagPow T r (hC.1.1 (e (k + j)) (he_mem (k + j)))
  have hW_cov (r : Nat) (k : Nat) :
      IsRawOpenCover (prodTopSpace T r) (fun S => ∃ m ≥ k, S = blockPow r k m) := by
    constructor
    · rintro S ⟨m, _, rfl⟩; exact hblockPow_open r k m
    · intro x
      have hnotU (i : Nat) : ∃ y : X, ¬ e i y := by
        apply Classical.byContradiction
        intro hall
        have heq : e i = Set.univ := set_ext (fun z => ⟨fun _ => trivial, fun _ => by
          apply Classical.byContradiction; intro hnz; exact hall ⟨z, hnz⟩⟩)
        exact hC.1.2.2 (heq ▸ he_mem i)
      let f : Fin (r + k) → X := fun j =>
        if hj : j.val < r then x ⟨j.val, hj⟩
        else Classical.choose (hnotU (j.val - r))
      rcases hC.2 (r + k) f with ⟨U, hUC, hfU⟩
      rcases he_surj U hUC with ⟨n, rfl⟩
      have hkn : k ≤ n := by
        apply Classical.byContradiction
        intro hlt
        have hnlt : r + n < r + k := by omega
        have h1 := hfU ⟨r + n, hnlt⟩
        have h2 : ¬ e n (Classical.choose (hnotU n)) := Classical.choose_spec (hnotU n)
        have h3 : ¬ (r + n < r) := by omega
        simp only [f, h3, dite_false, Nat.add_sub_cancel_left] at h1
        exact h2 h1
      refine ⟨blockPow r k n, ⟨n, hkn, rfl⟩, n, hkn, Nat.le_refl n, fun i => ?_⟩
      have hi : i.val < r + k := by omega
      have := hfU ⟨i.val, hi⟩
      simpa [f, i.isLt] using this
  have hm_exists (r : Nat) (hr : r ≥ 1) :
      ∃ mr : Nat → Nat, (∀ k, k ≤ mr k) ∧
        ∀ x : Fin r → X, ∃ K, ∀ k ≥ K, blockPow r k (mr k) x := by
    rcases hH r hr (fun k S => ∃ m ≥ k, S = blockPow r k m) (hW_cov r) with ⟨F, hFsub, hFcov⟩
    let idxOf (k : Nat) (S : Set (Fin r → X)) : Nat :=
      if h : ∃ m ≥ k, S = blockPow r k m then Classical.choose h else k
    let mr (k : Nat) : Nat := max k (natMaxList ((F k).map (idxOf k)))
    refine ⟨mr, fun k => Nat.le_max_left _ _, fun x => ?_⟩
    rcases hFcov x with ⟨K, hK⟩
    refine ⟨K, fun k hk => ?_⟩
    rcases hK k hk with ⟨S, hSF, hxS⟩
    have hSm := hFsub k S hSF
    have hidx_spec : Classical.choose hSm ≥ k ∧ S = blockPow r k (Classical.choose hSm) :=
      Classical.choose_spec hSm
    have hidx_eq : idxOf k S = Classical.choose hSm := by
      dsimp only [idxOf]; simp only [hSm, dite_true]
    have hle : Classical.choose hSm ≤ mr k := by
      rw [← hidx_eq]
      exact Nat.le_trans (le_natMaxList (List.mem_map.mpr ⟨S, hSF, rfl⟩)) (Nat.le_max_right _ _)
    rw [hidx_spec.2] at hxS
    rcases hxS with ⟨n, hkn, hnm, hxn⟩
    exact ⟨n, hkn, Nat.le_trans hnm hle, hxn⟩
  let mr (r : Nat) : Nat → Nat :=
    if hr : r ≥ 1 then Classical.choose (hm_exists r hr) else id
  have hmr_cov (r : Nat) (hr : r ≥ 1) (x : Fin r → X) :
      ∃ K, ∀ k ≥ K, blockPow r k (mr r k) x := by
    dsimp only [mr]; simp only [hr, dite_true]; exact (Classical.choose_spec (hm_exists r hr)).2 x
  let M (k : Nat) : Nat := max k (finMax (k + 2) (fun r => mr r k))
  have hM_ge (k : Nat) : k ≤ M k := Nat.le_max_left _ _
  have hM_dom {r k : Nat} (hr : r ≤ k + 1) : mr r k ≤ M k :=
    Nat.le_trans (le_finMax (fun r => mr r k) (by omega)) (Nat.le_max_right _ _)
  let b : Nat → Nat := Nat.rec 0 (fun _ prev => M prev + 1)
  have hb_strict (j : Nat) : b j < b (j + 1) := by
    have := hM_ge (b j)
    show b j < M (b j) + 1
    omega
  have hb_ge (j : Nat) : j ≤ b j := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have := hb_strict j
      omega
  have hb_mono : ∀ {j₁ j₂}, j₁ ≤ j₂ → b j₁ ≤ b j₂ := by
    intro j₁ j₂ hle
    induction j₂ with
    | zero =>
      have hj : j₁ = 0 := by omega
      subst hj
      exact Nat.le_refl _
    | succ j₂ ih =>
      cases Nat.lt_or_eq_of_le hle with
      | inl hlt => exact Nat.le_trans (ih (Nat.le_of_lt_succ hlt)) (Nat.le_of_lt (hb_strict j₂))
      | inr heq => subst heq; exact Nat.le_refl _
  let G (j : Nat) : List (Set X) :=
    (List.range (b (j + 1) - b j)).map (fun off => e (b j + off))
  refine ⟨hC, G, ?_, ?_, ?_, ?_⟩
  · intro j U hUG
    simp only [G, List.mem_map, List.mem_range] at hUG
    rcases hUG with ⟨off, _, rfl⟩
    exact he_mem (b j + off)
  · intro U hUC
    rcases he_surj U hUC with ⟨n, rfl⟩
    have hex : ∃ j, n < b (j + 1) := ⟨n, by have := hb_ge (n + 1); omega⟩
    rcases nat_exists_min (fun j => n < b (j + 1)) hex with ⟨j, hnb, hmin⟩
    have hbn : b j ≤ n := by
      cases j with
      | zero => exact Nat.zero_le n
      | succ j' =>
        have := hmin j' (Nat.lt_succ_self j')
        omega
    refine ⟨j, ?_⟩
    simp only [G, List.mem_map, List.mem_range]
    exact ⟨n - b j, by omega, by congr 1; omega⟩
  · intro j₁ j₂ U hU₁ hU₂
    simp only [G, List.mem_map, List.mem_range] at hU₁ hU₂
    rcases hU₁ with ⟨o₁, ho₁, rfl⟩
    rcases hU₂ with ⟨o₂, ho₂, heq⟩
    have hidx : b j₁ + o₁ = b j₂ + o₂ := he_inj _ _ heq.symm
    apply Classical.byContradiction
    intro hne
    by_cases hlt : j₁ < j₂
    · have h1 : b (j₁ + 1) ≤ b j₂ := hb_mono hlt
      omega
    · have hgt : j₂ < j₁ := by omega
      have h1 : b (j₂ + 1) ≤ b j₁ := hb_mono hgt
      omega
  · intro r f
    cases r with
    | zero =>
      refine ⟨0, fun j _ => ⟨e (b j), ?_, fun i => Fin.elim0 i⟩⟩
      simp only [G, List.mem_map, List.mem_range]
      have := hb_strict j
      exact ⟨0, by omega, by simp⟩
    | succ r' =>
      rcases hmr_cov (r' + 1) (Nat.succ_pos r') f with ⟨K, hK⟩
      refine ⟨max K r', fun j hj => ?_⟩
      have hbjK : K ≤ b j := Nat.le_trans (Nat.le_trans (Nat.le_max_left K r') hj) (hb_ge j)
      have hbjr : r' + 1 ≤ b j + 1 := by
        have := Nat.le_trans (Nat.le_max_right K r') hj
        have := hb_ge j
        omega
      rcases hK (b j) hbjK with ⟨n, hbn, hnm, hfn⟩
      have hnM : n ≤ M (b j) := Nat.le_trans hnm (hM_dom hbjr)
      refine ⟨e n, ?_, hfn⟩
      simp only [G, List.mem_map, List.mem_range]
      exact ⟨n - b j, by show n - b j < M (b j) + 1 - b j; omega, by congr 1; omega⟩

/-! ## 8. Main Game Theorem: All-Powers-Menger + Lindelof Implies ONE Has No Winning Strategy -/

/-- Open set `W^{(t)}(k_0, ..., k_d) ⊆ X^r` in the Hurewicz-type tree reduction. -/
private def Wset {X : Type} {r : Nat} (V : List Nat → Nat → Set (Fin r → X))
    (t ks : List Nat) : Set (Fin r → X) :=
  listInter ((List.range ks.length).flatMap (fun m =>
    (boundedLists (ks.take m)).map (fun u => V (t ++ u) (ks.getD m 0))))

private theorem Wset_open {X : Type} {T : TopSpace X} {r : Nat}
    (V : List Nat → Nat → Set (Fin r → X))
    (hVopen : ∀ s k, (prodTopSpace T r).IsOpen (V s k))
    (t ks : List Nat) : (prodTopSpace T r).IsOpen (Wset V t ks) := by
  apply (prodTopSpace T r).isOpen_listInter
  intro S hS
  simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hS
  rcases hS with ⟨m, _, u, _, rfl⟩
  exact hVopen (t ++ u) (ks.getD m 0)

private theorem Wset_mem {X : Type} {r : Nat} (V : List Nat → Nat → Set (Fin r → X))
    (t ks : List Nat) (x : Fin r → X) :
    Wset V t ks x ↔
      ∀ m < ks.length, ∀ u, u ∈ boundedLists (ks.take m) → V (t ++ u) (ks.getD m 0) x := by
  unfold Wset listInter
  simp only [List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · intro h m hm u hu
    exact h (V (t ++ u) (ks.getD m 0)) ⟨m, hm, u, hu, rfl⟩
  · rintro h S ⟨m, hm, u, hu, rfl⟩
    exact h m hm u hu

private theorem Wset_covers {X : Type} {r : Nat} (V : List Nat → Nat → Set (Fin r → X))
    (hVmono : ∀ s {k₁ k₂}, k₁ ≤ k₂ → Set.subset (V s k₁) (V s k₂))
    (hVcov : ∀ u : List Nat, ∀ x : Fin r → X, ∃ k, V (t ++ u) k x)
    (d : Nat) (x : Fin r → X) :
    ∃ ks : List Nat, ks.length = d + 1 ∧ Wset V t ks x := by
  classical
  have aux : ∀ len, ∃ ks : List Nat, ks.length = len ∧ Wset V t ks x := by
    intro len
    induction len with
    | zero =>
      refine ⟨[], rfl, (Wset_mem V t [] x).mpr (fun m hm => False.elim (Nat.not_lt_zero m hm))⟩
    | succ len ih =>
      rcases ih with ⟨ks, hlen, hWks⟩
      let c (u : List Nat) : Nat := Classical.choose (hVcov u x)
      have hc (u : List Nat) : V (t ++ u) (c u) x := Classical.choose_spec (hVcov u x)
      let k_next := natMaxList ((boundedLists ks).map c)
      refine ⟨ks ++ [k_next], by simp [hlen], ?_⟩
      apply (Wset_mem V t (ks ++ [k_next]) x).mpr
      intro m hm u hu
      simp only [List.length_append, List.length_singleton] at hm
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm) with
      | inl hlt =>
        have htake : (ks ++ [k_next]).take m = ks.take m := by
          rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
        have hgetD : (ks ++ [k_next]).getD m 0 = ks.getD m 0 := by
          have hlt' : m < (ks ++ [k_next]).length := by simp; omega
          simp only [List.getD, hlt, hlt', List.getElem?_eq_getElem, List.getElem_append_left hlt]
        rw [htake] at hu
        rw [hgetD]
        exact (Wset_mem V t ks x).mp hWks m hlt u hu
      | inr heq =>
        subst heq
        have htake : (ks ++ [k_next]).take ks.length = ks := by simp
        have hgetD : (ks ++ [k_next]).getD ks.length 0 = k_next := by
          have hlt' : ks.length < (ks ++ [k_next]).length := by simp
          simp only [List.getD, hlt', List.getElem?_eq_getElem,
            List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
          rfl
        rw [htake] at hu
        rw [hgetD]
        have hle : c u ≤ k_next := le_natMaxList (List.mem_map.mpr ⟨u, hu, rfl⟩)
        exact hVmono (t ++ u) hle x (hc u)
  exact aux (d + 1)

/-- Node in the countable strategy tree built from a legal strategy `σ` of ONE. -/
private structure TreeNode {X : Type} (σ : List (List (Set X)) → Set (Set X)) where
  hist : List (List (Set X))
  enum : Nat → Set X
  legal : IsLegalPrefix σ hist
  mem : ∀ i, σ hist (enum i)
  cov : ∀ x : Fin (hist.length + 1) → X, ∃ i, diagPow (hist.length + 1) (enum i) x

/-- Main Game Theorem (strong form): If every finite power `X^r` (`r ≥ 1`) is Lindelof and Menger,
    and `X` is nonempty, then against any legal strategy `σ` of ONE in `G_fin({O_{n+1}}, ·)`,
    there is a legal play `play` of TWO such that `⋃_n play n` is a countable `omega`-cover of `X`. -/
theorem pow_menger_implies_two_wins_countable_omega {X : Type} {T : TopSpace X}
    (hne : Nonempty X)
    (hL : ∀ r ≥ 1, IsLindelof (prodTopSpace T r))
    (hM : ∀ r ≥ 1, IsMenger (prodTopSpace T r))
    (σ : List (List (Set X)) → Set (Set X))
    (hσ : IsLegalOneStrategy (fun n => IsNCover T (n + 1)) σ) :
    ∃ play : Nat → List (Set X), IsLegalTwoPlay σ play ∧
      IsOmegaCover T (fun U => ∃ n, U ∈ play n) ∧
      ∃ e : Nat → Set X, (∀ n, ∃ m, e n ∈ play m) ∧
        ∀ U, (∃ m, U ∈ play m) → ∃ n, e n = U := by
  classical
  -- Step 1: Extract a countable `(n+1)`-subcover from any `(n+1)`-cover via Lindelof of `X^(n+1)`.
  have hcnt_ncov : ∀ (n : Nat) (C : Set (Set X)), IsNCover T (n + 1) C →
      ∃ e : Nat → Set X, (∀ i, C (e i)) ∧ ∀ x : Fin (n + 1) → X, ∃ i, diagPow (n + 1) (e i) x := by
    intro n C hC
    let D : Set (Set (Fin (n + 1) → X)) := fun S => ∃ U, C U ∧ S = diagPow (n + 1) U
    have hDraw : IsRawOpenCover (prodTopSpace T (n + 1)) D := by
      constructor
      · rintro S ⟨U, hUC, rfl⟩; exact isOpen_diagPow T (n + 1) (hC.1.1 U hUC)
      · intro x
        rcases hC.2 x with ⟨U, hUC, hxU⟩
        exact ⟨diagPow (n + 1) U, ⟨U, hUC, rfl⟩, hxU⟩
    rcases hne with ⟨x0⟩
    rcases hC.1.2.1 x0 with ⟨U0, hU0, _⟩
    rcases hL (n + 1) (Nat.succ_pos n) D hDraw ⟨diagPow (n + 1) U0, U0, hU0, rfl⟩ with
      ⟨eD, heD_mem, heD_cov⟩
    refine ⟨fun i => Classical.choose (heD_mem i),
      fun i => (Classical.choose_spec (heD_mem i)).1, fun x => ?_⟩
    rcases heD_cov x with ⟨i, hxi⟩
    exact ⟨i, (Classical.choose_spec (heD_mem i)).2 ▸ hxi⟩

  -- Step 2: Build the strategy tree via `List.foldl` over `TreeNode σ`.
  let rootNode : TreeNode σ :=
    have hleg0 : IsLegalPrefix σ [] := fun k hk => False.elim (Nat.not_lt_zero k hk)
    let hcnt0 := hcnt_ncov 0 (σ []) (hσ [] hleg0)
    ⟨[], Classical.choose hcnt0, hleg0,
      (Classical.choose_spec hcnt0).1, (Classical.choose_spec hcnt0).2⟩
  let stepNode (nd : TreeNode σ) (k : Nat) : TreeNode σ :=
    let move : List (Set X) := (List.range (k + 1)).map nd.enum
    let newH : List (List (Set X)) := nd.hist ++ [move]
    have hleg : IsLegalPrefix σ newH := by
      intro j hj U hU
      simp only [newH, List.length_append, List.length_singleton] at hj
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
      | inl hlt =>
        have htake : newH.take j = nd.hist.take j := by
          simp only [newH]
          rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
        rw [htake]
        have hget : newH[j] = nd.hist[j] := by
          simp only [newH]
          rw [List.getElem_append_left hlt]
        rw [hget] at hU
        exact nd.legal j hlt U hU
      | inr heq =>
        subst heq
        have htake : newH.take nd.hist.length = nd.hist := by simp [newH]
        rw [htake]
        have hget : newH[nd.hist.length] = move := by simp [newH]
        rw [hget] at hU
        simp only [move, List.mem_map] at hU
        rcases hU with ⟨i, _, rfl⟩
        exact nd.mem i
    let hcnt := hcnt_ncov newH.length (σ newH) (hσ newH hleg)
    ⟨newH, Classical.choose hcnt, hleg,
      (Classical.choose_spec hcnt).1, (Classical.choose_spec hcnt).2⟩
  let nodeOf (s : List Nat) : TreeNode σ := s.foldl stepNode rootNode
  let H (s : List Nat) : List (List (Set X)) := (nodeOf s).hist
  let Utree (s : List Nat) : Nat → Set X := (nodeOf s).enum
  have hH_nil : H [] = [] := rfl
  have hH_step (s : List Nat) (k : Nat) :
      H (s ++ [k]) = H s ++ [(List.range (k + 1)).map (Utree s)] := by
    simp only [H, Utree, nodeOf, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rfl
  have hH_len : ∀ s : List Nat, (H s).length = s.length := by
    intro s
    have hacc : ∀ (t : List Nat) (nd : TreeNode σ),
        (t.foldl stepNode nd).hist.length = nd.hist.length + t.length := by
      intro t
      induction t with
      | nil => intro nd; simp
      | cons a ts ih =>
        intro nd
        simp only [List.foldl_cons, List.length_cons]
        rw [ih (stepNode nd a)]
        have : (stepNode nd a).hist.length = nd.hist.length + 1 := by simp [stepNode]
        omega
    have := hacc s rootNode
    simpa [H, nodeOf, rootNode] using this
  have hH_leg (s : List Nat) : IsLegalPrefix σ (H s) := (nodeOf s).legal
  have hU_mem (s : List Nat) (i : Nat) : σ (H s) (Utree s i) := (nodeOf s).mem i
  have hU_cov (s : List Nat) :
      ∀ x : Fin (s.length + 1) → X, ∃ i, diagPow (s.length + 1) (Utree s i) x := by
    intro x
    let x' : Fin ((H s).length + 1) → X := fun j => x ⟨j.val, by rw [← hH_len s]; exact j.isLt⟩
    rcases (nodeOf s).cov x' with ⟨i, hxi⟩
    refine ⟨i, fun j => ?_⟩
    have hj : j.val < (H s).length + 1 := by rw [hH_len s]; exact j.isLt
    exact hxi ⟨j.val, hj⟩

  -- Step 3: Build increasing open covers `Vfam r s k` and apply Menger on `X^r`.
  let Vfam (r : Nat) (s : List Nat) (k : Nat) : Set (Fin r → X) :=
    fun x => ∃ i ≤ k, diagPow r (Utree s i) x
  have hV_open (r : Nat) (s : List Nat) (k : Nat) :
      (prodTopSpace T r).IsOpen (Vfam r s k) := by
    have heq : Vfam r s k = listUnion ((List.range (k + 1)).map (fun i => diagPow r (Utree s i))) := by
      apply set_ext; intro x; constructor
      · rintro ⟨i, hik, hxi⟩
        exact ⟨diagPow r (Utree s i), List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩, hxi⟩
      · rintro ⟨S, hS, hxS⟩
        simp only [List.mem_map, List.mem_range] at hS
        rcases hS with ⟨i, hi, rfl⟩
        exact ⟨i, by omega, hxS⟩
    rw [heq]
    apply (prodTopSpace T r).isOpen_listUnion
    intro S hS
    simp only [List.mem_map] at hS
    rcases hS with ⟨i, _, rfl⟩
    have hnc : IsNCover T (s.length + 1) (σ (H s)) := by
      have := hσ (H s) (hH_leg s)
      rwa [hH_len s] at this
    exact isOpen_diagPow T r (hnc.1.1 (Utree s i) (hU_mem s i))
  have hV_mono (r : Nat) (s : List Nat) {k₁ k₂ : Nat} (hle : k₁ ≤ k₂) :
      Set.subset (Vfam r s k₁) (Vfam r s k₂) :=
    fun x ⟨i, hi, hxi⟩ => ⟨i, Nat.le_trans hi hle, hxi⟩
  have hV_cov (t u : List Nat) (x : Fin (t.length + 1) → X) :
      ∃ k, Vfam (t.length + 1) (t ++ u) k x := by
    let r := t.length + 1
    have hle : r ≤ (t ++ u).length + 1 := by simp [r]
    let x' : Fin ((t ++ u).length + 1) → X := fun j =>
      if hj : j.val < r then x ⟨j.val, hj⟩ else x ⟨0, Nat.succ_pos t.length⟩
    rcases hU_cov (t ++ u) x' with ⟨i, hxi⟩
    refine ⟨i, i, Nat.le_refl i, fun j => ?_⟩
    have hj : j.val < (t ++ u).length + 1 := Nat.lt_of_lt_of_le j.isLt hle
    have hval := hxi ⟨j.val, hj⟩
    have hlt : j.val < r := j.isLt
    simp only [x', hlt, dite_true] at hval
    exact hval

  have h_exists (t : List Nat) :
      ∃ ht : Nat → Nat, ∀ (x : Fin (t.length + 1) → X) (d0 : Nat),
        ∃ d ≥ d0, ∃ ks : List Nat, ks.length = d + 1 ∧
          Wset (Vfam (t.length + 1)) t ks x ∧ ks.getD d 0 ≤ ht d := by
    let r := t.length + 1
    let Wcov (d : Nat) : Set (Set (Fin r → X)) :=
      fun S => ∃ ks : List Nat, ks.length = d + 1 ∧ S = Wset (Vfam r) t ks
    have hWcov_raw (d : Nat) : IsRawOpenCover (prodTopSpace T r) (Wcov d) := by
      constructor
      · rintro S ⟨ks, _, rfl⟩; exact Wset_open (Vfam r) (hV_open r) t ks
      · intro x
        rcases Wset_covers (Vfam r) (hV_mono r) (hV_cov t) d x with ⟨ks, hlen, hWx⟩
        exact ⟨Wset (Vfam r) t ks, ⟨ks, hlen, rfl⟩, hWx⟩
    have hMp (p : Nat) :=
      hM r (Nat.succ_pos t.length) (fun j => Wcov (pair p j)) (fun j => hWcov_raw (pair p j))
    let Fp (p : Nat) : Nat → List (Set (Fin r → X)) := Classical.choose (hMp p)
    have hFp_sub (p j : Nat) (S : Set (Fin r → X)) (hS : S ∈ Fp p j) : Wcov (pair p j) S :=
      (Classical.choose_spec (hMp p)).1 j S hS
    have hFp_cov (p : Nat) (x : Fin r → X) : ∃ j, listUnion (Fp p j) x :=
      (Classical.choose_spec (hMp p)).2 x
    let lastCoord (d : Nat) (S : Set (Fin r → X)) : Nat :=
      if h : Wcov d S then (Classical.choose h).getD d 0 else 0
    let ht (d : Nat) : Nat :=
      finMax (d + 1) (fun p =>
        finMax (d + 1) (fun j =>
          if pair p j = d then natMaxList ((Fp p j).map (lastCoord d)) else 0))
    refine ⟨ht, fun x d0 => ?_⟩
    rcases hFp_cov d0 x with ⟨j, S, hSF, hxS⟩
    let d := pair d0 j
    have hd0 : d0 ≤ d := pair_ge_left d0 j
    have hj_le : j ≤ d := by unfold d pair; omega
    have hSW : Wcov d S := hFp_sub d0 j S hSF
    let ks := Classical.choose hSW
    have hks_len : ks.length = d + 1 := (Classical.choose_spec hSW).1
    have hks_eq : S = Wset (Vfam r) t ks := (Classical.choose_spec hSW).2
    refine ⟨d, hd0, ks, hks_len, hks_eq ▸ hxS, ?_⟩
    have hlc : ks.getD d 0 = lastCoord d S := by
      dsimp only [lastCoord]; simp only [hSW, dite_true]; rfl
    rw [hlc]
    have h1 : lastCoord d S ≤ natMaxList ((Fp d0 j).map (lastCoord d)) :=
      le_natMaxList (List.mem_map.mpr ⟨S, hSF, rfl⟩)
    have h2 : natMaxList ((Fp d0 j).map (lastCoord d)) ≤
        finMax (d + 1) (fun j' => if pair d0 j' = d then natMaxList ((Fp d0 j').map (lastCoord d)) else 0) := by
      have := le_finMax (fun j' => if pair d0 j' = d then natMaxList ((Fp d0 j').map (lastCoord d)) else 0)
        (show j < d + 1 by omega)
      simpa [d] using this
    have h3 : finMax (d + 1) (fun j' => if pair d0 j' = d then natMaxList ((Fp d0 j').map (lastCoord d)) else 0) ≤ ht d :=
      le_finMax (fun p => finMax (d + 1) (fun j' => if pair p j' = d then natMaxList ((Fp p j').map (lastCoord d)) else 0))
        (show d0 < d + 1 by omega)
    exact Nat.le_trans h1 (Nat.le_trans h2 h3)

  let ht (t : List Nat) : Nat → Nat := Classical.choose (h_exists t)
  have hht_spec (t : List Nat) := Classical.choose_spec (h_exists t)

  -- Step 4: Diagonalize `ht t` over all `t : List Nat` into a single play `g : Nat → Nat`.
  let g (n : Nat) : Nat :=
    finMax (n + 1) (fun q =>
      let t := decodeList q
      if t.length ≤ n then ht t (n - t.length) else 0)
  have hg_dom (t : List Nat) {d : Nat} (hd : encodeList t ≤ d) :
      ht t d ≤ g (t.length + d) := by
    let n := t.length + d
    let q := encodeList t
    have hqn : q < n + 1 := by omega
    have h1 := le_finMax (fun q' =>
      let t' := decodeList q'
      if t'.length ≤ n then ht t' (n - t'.length) else 0) hqn
    dsimp only [q] at h1
    rw [decodeList_encodeList] at h1
    have hlen : t.length ≤ n := Nat.le_add_right _ _
    simp only [hlen, ite_true] at h1
    have hsub : n - t.length = d := Nat.add_sub_cancel_left t.length d
    rw [hsub] at h1
    exact h1

  -- Step 5: Define TWO's play `play n = [Utree (gPref n) 0, ..., Utree (gPref n) (g n)]`.
  let gPref (n : Nat) : List Nat := (List.range n).map g
  let play (n : Nat) : List (Set X) := (List.range (g n + 1)).map (Utree (gPref n))
  have hH_gPref : ∀ n, H (gPref n) = playPrefix play n := by
    intro n
    induction n with
    | zero =>
      simp only [gPref, playPrefix, List.range_zero, List.map_nil]
      exact hH_nil
    | succ n ih =>
      have hgP : gPref (n + 1) = gPref n ++ [g n] := by
        simp [gPref, List.range_succ]
      have hpP : playPrefix play (n + 1) = playPrefix play n ++ [play n] := by
        simp [playPrefix, List.range_succ]
      rw [hgP, hH_step, ih, hpP]
  have hplay_legal : IsLegalTwoPlay σ play := by
    intro n U hU
    simp only [play, List.mem_map] at hU
    rcases hU with ⟨i, _, rfl⟩
    rw [← hH_gPref n]
    exact hU_mem (gPref n) i
  have hplay_nCover (n : Nat) : IsNCover T (n + 1) (σ (playPrefix play n)) := by
    rw [← hH_gPref n]
    have := hσ (H (gPref n)) (hH_leg (gPref n))
    have hlen : (H (gPref n)).length = n := by
      rw [hH_len (gPref n)]
      simp [gPref]
    rwa [hlen] at this

  -- Step 6: Prove that `⋃_n play n` is an `omega`-cover of `X` and is countable.
  have hplay_omega : IsOmegaCover T (fun U => ∃ n, U ∈ play n) := by
    have hcov_r : ∀ (r : Nat) (x : Fin (r + 1) → X),
        ∃ n, ∃ U, U ∈ play n ∧ ∀ i, U (x i) := by
      intro r x
      let t := gPref r
      have ht_len : t.length = r := by simp [t, gPref]
      let x' : Fin (t.length + 1) → X := fun i => x ⟨i.val, by omega⟩
      rcases hht_spec t x' (encodeList t) with ⟨d, hd, ks, hks_len, hWx, hks_le⟩
      have hgd : ks.getD d 0 ≤ g (t.length + d) :=
        Nat.le_trans hks_le (hg_dom t hd)
      have hex : ∃ m, m < ks.length ∧ ks.getD m 0 ≤ g (t.length + m) :=
        ⟨d, by omega, hgd⟩
      rcases nat_exists_min (fun m => m < ks.length ∧ ks.getD m 0 ≤ g (t.length + m)) hex with
        ⟨m, ⟨hm_lt, hm_le⟩, hm_min⟩
      let u : List Nat := (List.range m).map (fun i => g (t.length + i))
      have hu_bdd : u ∈ boundedLists (ks.take m) := by
        apply (mem_boundedLists (ks.take m) u).mpr
        have htake_len : (ks.take m).length = m := by
          rw [List.length_take]; omega
        refine ⟨by simp [u, htake_len], fun i hi => ?_⟩
        have him : i < m := htake_len ▸ hi
        have hu_get : u.getD i 0 = g (t.length + i) := by
          simp [u, List.getD, him]
        have hks_get : (ks.take m).getD i 0 = ks.getD i 0 := by
          have hi_ks : i < ks.length := by omega
          simp only [List.getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi_ks,
            Option.getD_some, List.getElem_take]
        rw [hu_get, hks_get]
        have hnot := hm_min i him
        apply Classical.byContradiction
        intro hge
        exact hnot ⟨by omega, by omega⟩
      have hxV : Vfam (t.length + 1) (t ++ u) (ks.getD m 0) x' :=
        (Wset_mem (Vfam (t.length + 1)) t ks x').mp hWx m hm_lt u hu_bdd
      have hxVg : Vfam (t.length + 1) (t ++ u) (g (t.length + m)) x' :=
        hV_mono (t.length + 1) (t ++ u) hm_le x' hxV
      have htu : t ++ u = gPref (r + m) := by
        apply List.ext_getElem
        · simp [t, u, gPref]
        · intro i hi₁ hi₂
          simp only [List.length_append, List.length_map, List.length_range, t, u, gPref] at hi₁ hi₂ ⊢
          by_cases hir : i < r
          · rw [List.getElem_append_left (by simp [hir])]
            simp
          · rw [List.getElem_append_right (by simp; omega)]
            simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range]
            congr 1; omega
      rcases hxVg with ⟨idx, hidx_le, hidx_cov⟩
      rw [htu] at hidx_cov
      refine ⟨r + m, Utree (gPref (r + m)) idx, ?_, fun i => ?_⟩
      · simp only [play, List.mem_map, List.mem_range]
        exact ⟨idx, by rw [← ht_len]; omega, rfl⟩
      · exact hidx_cov ⟨i.val, by omega⟩
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rintro U ⟨n, hU⟩
      exact (hplay_nCover n).1.1 U (hplay_legal n U hU)
    · intro x
      rcases hcov_r 0 (fun _ => x) with ⟨n, U, hU, hxU⟩
      exact ⟨U, ⟨n, hU⟩, hxU ⟨0, Nat.zero_lt_one⟩⟩
    · rintro ⟨n, hU⟩
      exact (hplay_nCover n).1.2.2 (hplay_legal n Set.univ hU)
    · intro k f
      cases k with
      | zero =>
        rcases hne with ⟨x0⟩
        rcases hcov_r 0 (fun _ => x0) with ⟨n, U, hU, _⟩
        exact ⟨U, ⟨n, hU⟩, fun i => Fin.elim0 i⟩
      | succ k' =>
        rcases hcov_r k' f with ⟨n, U, hU, hfU⟩
        exact ⟨U, ⟨n, hU⟩, hfU⟩

  -- Step 7: Witness countability of `⋃_n play n` via Cantor pairing `pair n i`.
  have hplay_cnt : ∃ e : Nat → Set X, (∀ k, ∃ m, e k ∈ play m) ∧
      ∀ U, (∃ m, U ∈ play m) → ∃ k, e k = U := by
    let e (k : Nat) : Set X :=
      if h : ∃ n i, i ≤ g n ∧ pair n i = k then
        Utree (gPref (Classical.choose h)) (Classical.choose (Classical.choose_spec h))
      else Utree (gPref 0) 0
    refine ⟨e, ?_, ?_⟩
    · intro k
      dsimp only [e]
      split
      · rename_i h
        let n := Classical.choose h
        let i := Classical.choose (Classical.choose_spec h)
        have hi : i ≤ g n := (Classical.choose_spec (Classical.choose_spec h)).1
        refine ⟨n, ?_⟩
        simp only [play, List.mem_map, List.mem_range]
        exact ⟨i, by omega, rfl⟩
      · refine ⟨0, ?_⟩
        simp only [play, List.mem_map, List.mem_range]
        exact ⟨0, Nat.zero_lt_succ _, rfl⟩
    · rintro U ⟨n, hU⟩
      simp only [play, List.mem_map, List.mem_range] at hU
      rcases hU with ⟨i, hi, rfl⟩
      refine ⟨pair n i, ?_⟩
      dsimp only [e]
      have hex : ∃ n' i', i' ≤ g n' ∧ pair n' i' = pair n i := ⟨n, i, by omega, rfl⟩
      simp only [hex, dite_true]
      let n' := Classical.choose hex
      let i' := Classical.choose (Classical.choose_spec hex)
      have hp : n' = n ∧ i' = i := pair_inj (Classical.choose_spec (Classical.choose_spec hex)).2
      change Utree (gPref n') i' = Utree (gPref n) i
      rw [hp.1, hp.2]
  exact ⟨play, hplay_legal, hplay_omega, hplay_cnt⟩

/-! ## 9. Complete Resolution of Problem 13.6 (Both `Omega` and `Omega^gp`) -/

/-- **Main Theorem A (Problem 13.6, `V = Omega`):**
    For any nonempty topological space `X` whose finite powers are all Lindelof,
    ONE has no winning strategy in `G_fin({O_{n+1}}, Omega)` if and only if
    `X` satisfies `S_fin(Omega, Omega)`. -/
theorem problem_13_6_omega {X : Type} (T : TopSpace X) (hne : Nonempty X)
    (hL : ∀ r ≥ 1, IsLindelof (prodTopSpace T r)) :
    OneNoWinningStrategy (fun n => IsNCover T (n + 1)) (IsOmegaCover T) ↔
      S_fin (IsOmegaCover T) (IsOmegaCover T) := by
  constructor
  · exact oneNoWinning_implies_sfin (fun n _ h => omegaCover_is_nCover h (n + 1))
  · intro hS hwin
    rcases hwin with ⟨σ, hσ, hσ_win⟩
    have hM : ∀ r ≥ 1, IsMenger (prodTopSpace T r) :=
      fun r _ => sfin_omega_implies_pow_menger hS r
    rcases pow_menger_implies_two_wins_countable_omega hne hL hM σ hσ with
      ⟨play, hleg, hom, _⟩
    exact hσ_win play hleg hom

/-- **Main Theorem B (Problem 13.6, `V = Omega^gp`):**
    For any nonempty topological space `X` whose finite powers are all Lindelof,
    ONE has no winning strategy in `G_fin({O_{n+1}}, Omega^gp)` if and only if
    `X` satisfies `S_fin(Omega, Omega^gp)`. -/
theorem problem_13_6_omegaGp {X : Type} (T : TopSpace X) (hne : Nonempty X)
    (hL : ∀ r ≥ 1, IsLindelof (prodTopSpace T r)) :
    OneNoWinningStrategy (fun n => IsNCover T (n + 1)) (IsOmegaGpCover T) ↔
      S_fin (IsOmegaCover T) (IsOmegaGpCover T) := by
  constructor
  · exact oneNoWinning_implies_sfin (fun n _ h => omegaCover_is_nCover h (n + 1))
  · intro hS hwin
    rcases hwin with ⟨σ, hσ, hσ_win⟩
    have hH : ∀ r ≥ 1, IsHurewicz (prodTopSpace T r) :=
      fun r _ => sfin_omegaGp_implies_pow_hurewicz hS r
    have hM : ∀ r ≥ 1, IsMenger (prodTopSpace T r) :=
      fun r hr => hurewicz_implies_menger (hH r hr)
    rcases pow_menger_implies_two_wins_countable_omega hne hL hM σ hσ with
      ⟨play, hleg, hom, hcnt⟩
    exact hσ_win play hleg (countable_omega_is_omegaGp hH hom hcnt)

/-- **Corollary C1 (Second-Countable Spaces / Sets of Reals, `V = Omega`):** -/
theorem problem_13_6_secondCountable_omega {X : Type} (T : TopSpace X) (hne : Nonempty X)
    (hSC : IsSecondCountable T) :
    OneNoWinningStrategy (fun n => IsNCover T (n + 1)) (IsOmegaCover T) ↔
      S_fin (IsOmegaCover T) (IsOmegaCover T) :=
  problem_13_6_omega T hne (fun r _ => secondCountable_pow_lindelof T hSC r)

/-- **Corollary C2 (Second-Countable Spaces / Sets of Reals, `V = Omega^gp`):** -/
theorem problem_13_6_secondCountable_omegaGp {X : Type} (T : TopSpace X) (hne : Nonempty X)
    (hSC : IsSecondCountable T) :
    OneNoWinningStrategy (fun n => IsNCover T (n + 1)) (IsOmegaGpCover T) ↔
      S_fin (IsOmegaCover T) (IsOmegaGpCover T) :=
  problem_13_6_omegaGp T hne (fun r _ => secondCountable_pow_lindelof T hSC r)

end StrongSelectionGames
