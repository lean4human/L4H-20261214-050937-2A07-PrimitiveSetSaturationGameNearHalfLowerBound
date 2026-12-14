import Mathlib

def wishpool_target_prop : Prop := (
let isPrimitive (n : ℕ) (claimed : Finset ℕ) : Prop :=
  claimed ⊆ Finset.Icc 2 n ∧
    ∀ a ∈ claimed, ∀ b ∈ claimed, a ≠ b → ¬ a ∣ b
let legalMoves (n : ℕ) (claimed pool : Finset ℕ) : Finset ℕ :=
  open scoped Classical in
  pool.filter fun x => isPrimitive n (insert x claimed)
let gameValueAux (n : ℕ) : ℕ → Bool → Finset ℕ → Finset ℕ → ℕ :=
  Nat.rec (motive := fun _ => Bool → Finset ℕ → Finset ℕ → ℕ)
    (fun _ claimed _ => claimed.card)
    (fun _ next turn claimed pool =>
      let moves := legalMoves n claimed pool
      let value := fun x => next (!turn) (insert x claimed) (pool.erase x)
      let values := moves.image value
      if h : moves.Nonempty then
        let hvalues : values.Nonempty := h.image value
        if turn then values.max' hvalues else values.min' hvalues
      else
        claimed.card)
let gameLength (n : ℕ) : ℕ :=
  let pool : Finset ℕ := Finset.Icc 2 n
  gameValueAux n pool.card true ∅ pool
∀ ε : ℝ, 0 < ε →
  Filter.Eventually (fun n : ℕ => (gameLength n : ℝ) ≥ (1 - ε) * (n : ℝ) / 2) Filter.atTop

)
