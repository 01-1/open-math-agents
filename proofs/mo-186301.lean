import OMAStatements.S_mo_186301

namespace MO186301

inductive N5 : Type
  | bot | a | b | c | top
  deriving DecidableEq

def N5.leBool : N5 → N5 → Bool
  | .bot, _ => true
  | _, .top => true
  | .a, .a => true
  | .a, .b => true
  | .b, .b => true
  | .c, .c => true
  | _, _ => false

def N5.supOp : N5 → N5 → N5
  | .bot, x => x
  | x, .bot => x
  | .top, _ => .top
  | _, .top => .top
  | .a, .a => .a
  | .a, .b => .b
  | .b, .a => .b
  | .b, .b => .b
  | .c, .c => .c
  | _, _ => .top

def N5.infOp : N5 → N5 → N5
  | .top, x => x
  | x, .top => x
  | .bot, _ => .bot
  | _, .bot => .bot
  | .a, .a => .a
  | .a, .b => .a
  | .b, .a => .a
  | .b, .b => .b
  | .c, .c => .c
  | _, _ => .bot

instance : LE N5 := ⟨fun x y => N5.leBool x y = true⟩
instance : DecidableRel (· ≤ · : N5 → N5 → Prop) :=
  fun x y => show Decidable (N5.leBool x y = true) from inferInstance
instance : Bot N5 := ⟨.bot⟩
instance : Top N5 := ⟨.top⟩

instance : Lattice N5 where
  sup := N5.supOp
  inf := N5.infOp
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z := by cases x <;> cases y <;> cases z <;> decide
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z := by cases x <;> cases y <;> cases z <;> decide

instance : BoundedOrder N5 where
  le_top x := by cases x <;> decide
  bot_le x := by cases x <;> decide

end MO186301

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_186301.main) := by
  intro h
  have hinj := h MO186301.N5
  have h1 : Finsupp.single MO186301.N5.a (1 : ℝ) + Finsupp.single MO186301.N5.c 1
      - Finsupp.single (MO186301.N5.a ⊔ MO186301.N5.c) 1
      - Finsupp.single (MO186301.N5.a ⊓ MO186301.N5.c) 1 ∈ OMA.S_mo_186301.rel MO186301.N5 :=
    Submodule.subset_span (Set.mem_union_right _ ⟨(MO186301.N5.a, MO186301.N5.c), rfl⟩)
  have h2 : Finsupp.single MO186301.N5.b (1 : ℝ) + Finsupp.single MO186301.N5.c 1
      - Finsupp.single (MO186301.N5.b ⊔ MO186301.N5.c) 1
      - Finsupp.single (MO186301.N5.b ⊓ MO186301.N5.c) 1 ∈ OMA.S_mo_186301.rel MO186301.N5 :=
    Submodule.subset_span (Set.mem_union_right _ ⟨(MO186301.N5.b, MO186301.N5.c), rfl⟩)
  have hsub : Finsupp.single MO186301.N5.a (1 : ℝ) - Finsupp.single MO186301.N5.b 1
      ∈ OMA.S_mo_186301.rel MO186301.N5 := by
    have hdiff := Submodule.sub_mem _ h1 h2
    have hsup1 : MO186301.N5.a ⊔ MO186301.N5.c = MO186301.N5.top := rfl
    have hsup2 : MO186301.N5.b ⊔ MO186301.N5.c = MO186301.N5.top := rfl
    have hinf1 : MO186301.N5.a ⊓ MO186301.N5.c = MO186301.N5.bot := rfl
    have hinf2 : MO186301.N5.b ⊓ MO186301.N5.c = MO186301.N5.bot := rfl
    rw [hsup1, hsup2, hinf1, hinf2] at hdiff
    convert hdiff using 1
    abel
  have heq : OMA.S_mo_186301.toSimp MO186301.N5 MO186301.N5.a =
      OMA.S_mo_186301.toSimp MO186301.N5 MO186301.N5.b := by
    unfold OMA.S_mo_186301.toSimp
    rw [Submodule.Quotient.eq]
    exact hsub
  have hab := hinj heq
  cases hab
