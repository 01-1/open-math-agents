import OMAStatements.S_mo_186301

open OMA.S_mo_186301

private inductive N5 : Type
  | bot | a | b | c | top
  deriving DecidableEq

private def N5.le : N5 → N5 → Bool
  | .bot, _ | _, .top | .a, .a | .a, .b | .b, .b | .c, .c => true
  | _, _ => false

private def N5.sup : N5 → N5 → N5
  | .bot, x | x, .bot => x
  | .a, .a => .a
  | .a, .b | .b, .a | .b, .b => .b
  | .c, .c => .c
  | _, _ => .top

private def N5.inf : N5 → N5 → N5
  | .top, x | x, .top => x
  | .a, .a | .a, .b | .b, .a => .a
  | .b, .b => .b
  | .c, .c => .c
  | _, _ => .bot

private instance : Lattice N5 where
  le x y := N5.le x y = true
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide
  sup := N5.sup
  le_sup_left x y := by cases x <;> cases y <;> rfl
  le_sup_right x y := by cases x <;> cases y <;> rfl
  sup_le x y z := by cases x <;> cases y <;> cases z <;> decide
  inf := N5.inf
  inf_le_left x y := by cases x <;> cases y <;> rfl
  inf_le_right x y := by cases x <;> cases y <;> rfl
  le_inf x y z := by cases x <;> cases y <;> cases z <;> decide

private instance : BoundedOrder N5 where
  top := .top
  le_top x := by cases x <;> rfl
  bot := .bot
  bot_le x := by cases x <;> rfl

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_186301.main) := by
  intro h
  let s : N5 → (N5 →₀ ℝ) := fun x => Finsupp.single x 1
  have h1 : s N5.a + s N5.c - s (N5.a ⊔ N5.c) - s (N5.a ⊓ N5.c) ∈ rel N5 :=
    Submodule.subset_span (Or.inr ⟨(N5.a, N5.c), rfl⟩)
  have h2 : s N5.b + s N5.c - s (N5.b ⊔ N5.c) - s (N5.b ⊓ N5.c) ∈ rel N5 :=
    Submodule.subset_span (Or.inr ⟨(N5.b, N5.c), rfl⟩)
  have hsub : s N5.a - s N5.b ∈ rel N5 := by
    have heq : s N5.a - s N5.b =
        (s N5.a + s N5.c - s (N5.a ⊔ N5.c) - s (N5.a ⊓ N5.c)) -
        (s N5.b + s N5.c - s (N5.b ⊔ N5.c) - s (N5.b ⊓ N5.c)) := by
      change s N5.a - s N5.b =
        (s N5.a + s N5.c - s N5.top - s N5.bot) - (s N5.b + s N5.c - s N5.top - s N5.bot)
      abel
    exact heq ▸ Submodule.sub_mem _ h1 h2
  have hab : N5.a = N5.b := h N5 ((Submodule.Quotient.eq (rel N5)).mpr hsub)
  cases hab
