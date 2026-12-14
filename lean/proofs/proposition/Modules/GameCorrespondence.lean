import Target
import Erdos872R177.OriginalValue

open Finset
open Erdos872R177

def frozenPrimitive (n : ℕ) (claimed : Finset ℕ) : Prop :=
  claimed ⊆ Icc 2 n ∧
    ∀ a ∈ claimed, ∀ b ∈ claimed, a ≠ b → ¬ a ∣ b

noncomputable def frozenMoves (n : ℕ) (claimed pool : Finset ℕ) : Finset ℕ :=
  let isPrimitive (bound : ℕ) (chosen : Finset ℕ) : Prop :=
    chosen ⊆ Icc 2 bound ∧ ∀ a ∈ chosen, ∀ b ∈ chosen, a ≠ b → ¬ a ∣ b
  open scoped Classical in
  pool.filter fun x => isPrimitive n (insert x claimed)

noncomputable def frozenValue (n : ℕ) : ℕ → Bool → Finset ℕ → Finset ℕ → ℕ :=
  Nat.rec (motive := fun _ => Bool → Finset ℕ → Finset ℕ → ℕ)
    (fun _ claimed _ => claimed.card)
    (fun _ next turn claimed pool =>
      let moves := frozenMoves n claimed pool
      let value := fun x => next (!turn) (insert x claimed) (pool.erase x)
      let values := moves.image value
      if h : moves.Nonempty then
        let hvalues : values.Nonempty := h.image value
        if turn then values.max' hvalues else values.min' hvalues
      else
        claimed.card)

noncomputable def frozenLength (n : ℕ) : ℕ :=
  let pool := Icc 2 n
  frozenValue n pool.card true ∅ pool

theorem frozenPrimitive_insert {n x : ℕ} {claimed : Finset ℕ}
    (fresh : x ∉ claimed) :
    frozenPrimitive n (insert x claimed) ↔
      frozenPrimitive n claimed ∧ x ∈ Icc 2 n ∧ ∀ y ∈ claimed, ¬ Comparable x y := by
  constructor
  · intro h
    refine ⟨⟨(subset_insert x claimed).trans h.1, ?_⟩, h.1 (mem_insert_self x claimed), ?_⟩
    · intro a ha b hb hab
      exact h.2 a (mem_insert_of_mem ha) b (mem_insert_of_mem hb) hab
    · intro y hy hrel
      have hne : x ≠ y := fun e => fresh (e ▸ hy)
      rcases hrel with hxy | hyx
      · exact h.2 x (mem_insert_self x claimed) y (mem_insert_of_mem hy) hne hxy
      · exact h.2 y (mem_insert_of_mem hy) x (mem_insert_self x claimed) hne.symm hyx
  · rintro ⟨h, hx, hrels⟩
    refine ⟨insert_subset_iff.mpr ⟨hx, h.1⟩, ?_⟩
    intro a ha b hb hab
    rcases mem_insert.mp ha with hax | ha
    · subst a
      rcases mem_insert.mp hb with hbx | hb
      · exact (hab hbx.symm).elim
      · exact fun hd => hrels b hb (.inl hd)
    · rcases mem_insert.mp hb with hbx | hb
      · subst b
        exact fun hd => hrels a ha (.inr hd)
      · exact h.2 a ha b hb hab

theorem frozenMoves_child {n x : ℕ} {claimed pool : Finset ℕ}
    (hd : Disjoint claimed pool) (hx : x ∈ frozenMoves n claimed pool) :
    frozenMoves n (insert x claimed) (pool.erase x) =
      afterSelect (frozenMoves n claimed pool) x := by
  classical
  have hx' := mem_filter.mp hx
  have hprimitive := hx'.2
  apply Finset.ext
  intro y
  have fresh (hy : y ∈ pool) : y ∉ claimed :=
    fun hyc => Finset.disjoint_left.mp hd hyc hy
  constructor
  · intro hy
    obtain ⟨hyerase, hvalid⟩ := mem_filter.mp hy
    have hne := ne_of_mem_erase hyerase
    have hy' := mem_of_mem_erase hyerase
    have hyFresh : y ∉ insert x claimed := by simp [hne, fresh hy']
    obtain ⟨_, hbound, hrels⟩ := (frozenPrimitive_insert hyFresh).mp hvalid
    have hbase := ((frozenPrimitive_insert
      (fun hc => Finset.disjoint_left.mp hd hc hx'.1)).mp hprimitive).1
    have hold := (frozenPrimitive_insert (fresh hy')).mpr
      ⟨hbase, hbound, fun z hz => hrels z (mem_insert_of_mem hz)⟩
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hy', hold⟩, ?_⟩
    intro hcomp
    exact hrels x (mem_insert_self x _) (hcomp.elim Or.inr Or.inl)
  · intro hy
    obtain ⟨hy0, hrel⟩ := mem_filter.mp hy
    obtain ⟨hy', hvalid⟩ := mem_filter.mp hy0
    have hne : y ≠ x := by
      intro eq
      subst y
      exact hrel (Or.inl dvd_rfl)
    have hyFresh : y ∉ insert x claimed := by simp [hne, fresh hy']
    obtain ⟨_, hbound, hrels⟩ := (frozenPrimitive_insert (fresh hy')).mp hvalid
    apply mem_filter.mpr
    refine ⟨mem_erase.mpr ⟨hne, hy'⟩, (frozenPrimitive_insert hyFresh).mpr ⟨hprimitive, hbound, ?_⟩⟩
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · intro hcomp
      exact hrel (hcomp.elim Or.inr Or.inl)
    · exact hrels z hz

private theorem maxImageAdd (s : Finset ℕ) (hs : s.Nonempty) (f g : ℕ → ℕ) (k : ℕ)
    (hfg : ∀ x ∈ s, f x = k + g x) :
    (s.image f).max' (hs.image f) = k + s.attach.sup' hs.attach (fun z => g z.val) := by
  apply le_antisymm
  · apply Finset.max'_le
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    rw [hfg x hx]
    exact Nat.add_le_add_left (Finset.le_sup' (fun z => g z.val)
      (Finset.mem_attach s ⟨x, hx⟩)) k
  · obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup' hs.attach (fun z => g z.val)
    rw [hx, ← hfg x.val x.property]
    exact Finset.le_max' _ _ (mem_image_of_mem _ x.property)

private theorem minImageAdd (s : Finset ℕ) (hs : s.Nonempty) (f g : ℕ → ℕ) (k : ℕ)
    (hfg : ∀ x ∈ s, f x = k + g x) :
    (s.image f).min' (hs.image f) = k + s.attach.inf' hs.attach (fun z => g z.val) := by
  apply le_antisymm
  · obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_inf' hs.attach (fun z => g z.val)
    rw [hx, ← hfg x.val x.property]
    exact Finset.min'_le _ _ (mem_image_of_mem _ x.property)
  · apply Finset.le_min'
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    rw [hfg x hx]
    exact Nat.add_le_add_left (Finset.inf'_le (fun z => g z.val)
      (Finset.mem_attach s ⟨x, hx⟩)) k

def turnPlayer : Bool → Player
  | true => Player.prolonger
  | false => Player.shortener

theorem frozenValue_eq_originalValue (n fuel : ℕ) (turn : Bool) (claimed pool : Finset ℕ)
    (hcard : pool.card ≤ fuel) (hdis : Disjoint claimed pool) :
    frozenValue n fuel turn claimed pool =
      claimed.card + originalValue (turnPlayer turn) (frozenMoves n claimed pool) := by
  classical
  induction fuel generalizing turn claimed pool with
  | zero =>
    have hpool : pool = ∅ := card_eq_zero.mp (Nat.le_zero.mp hcard)
    subst pool
    have he : frozenMoves n claimed ∅ = ∅ := by simp [frozenMoves]
    rw [he, originalValue.eq_def]
    simp [frozenValue]
  | succ fuel ih =>
    let moves := frozenMoves n claimed pool
    let f := fun x => frozenValue n fuel (!turn) (insert x claimed) (pool.erase x)
    let g := fun x => 1 + originalValue (turnPlayer (!turn)) (afterSelect moves x)
    have step : ∀ x ∈ moves, f x = claimed.card + g x := by
      intro x hx
      have hxp : x ∈ pool := (mem_filter.mp hx).1
      have hnew : x ∉ claimed := fun hc => Finset.disjoint_left.mp hdis hc hxp
      have hcard' : (pool.erase x).card ≤ fuel := by
        rw [card_erase_of_mem hxp]
        omega
      have hdis' : Disjoint (insert x claimed) (pool.erase x) :=
        disjoint_insert_left.mpr ⟨notMem_erase _ _, hdis.mono_right (erase_subset _ _)⟩
      dsimp only [f, g, moves]
      rw [ih _ _ _ hcard' hdis', frozenMoves_child hdis hx, card_insert_of_notMem hnew]
      omega
    change (if hm : moves.Nonempty then
      if turn then (moves.image f).max' (hm.image f) else (moves.image f).min' (hm.image f)
      else claimed.card) =
        claimed.card + originalValue (turnPlayer turn) moves
    conv_rhs => rw [originalValue.eq_def]
    by_cases hm : moves.Nonempty
    · cases turn
      · simpa only [dite_eq_left hm, turnPlayer, Bool.false_eq_true, ite_false,
          Bool.not_false, g] using minImageAdd moves hm f g claimed.card step
      · simpa only [dite_eq_left hm, turnPlayer, ite_true, Bool.not_true, g] using
          maxImageAdd moves hm f g claimed.card step
    · simp only [dite_eq_right hm, Nat.add_zero]

theorem frozenLength_eq_L (n : ℕ) : frozenLength n = L n := by
  have hm : frozenMoves n ∅ (Icc 2 n) = Icc 2 n := by
    classical
    unfold frozenMoves
    apply filter_eq_self.mpr
    intro x hx
    simp [frozenPrimitive, hx]
  unfold frozenLength
  rw [frozenValue_eq_originalValue n _ _ _ _ le_rfl (by simp), hm]
  simp [L, originalBoard, turnPlayer]
